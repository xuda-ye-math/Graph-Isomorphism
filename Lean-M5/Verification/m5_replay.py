"""Replay all locally authored M5 declarations, one dependency layer at a time."""
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess

from m5_receipt import compiler_parts, external_manifest, file_hash, local_layout, validate_log


OWN = {"GIModel", "GITheory", "GIReduce", "GIMachine", "Isomorphism", "Integration", "Verification"}
BRIDGE = {"GIReduce.Bound.LogSquared.HJ.Signature", "Integration.LogSquared.StringInterface",
          "Integration.LogSquared.StringProvider"}
FINAL = {"Verification.M5Audit", "Verification.M5Contract", "Verification.M5Controls",
         "Integration.LogSquared.Exports",
         "Integration.LogSquared.Main", "Integration.LogSquared.Heavy"}
MARKER = re.compile(r"CHECKED layer (\d+) modules (\d+) verified (\d+) proofs (\d+) omitted (\d+) aliases (\d+)")


def stamp():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def parts(work, name):
    path = work / "lib" / Path(*name.split(".")).with_suffix(".olean")
    return [path, Path(str(path) + ".server"), Path(str(path) + ".private")]


def partition(work, graph, order, cap=740 * 1024**2, limit=3900):
    """Split a topological order. Import the provider across its public boundary."""
    core = {n for n in graph if n.split(".")[0] in OWN}
    require(BRIDGE <= core and len(order) == len(set(order)) == len(graph) and
            set(order) == set(graph), "Invalid order or missing provider")
    result = [[n for n in order if n in BRIDGE]]
    batch, endpoint = [], []
    used = 0
    seen, end = set(), set()
    for n in order:
        require(set(graph[n]) <= seen, f"Incorrect topological order before {n}")
        seen.add(n)
        if n not in core:
            require(not core.intersection(graph[n]), f"Local dependency in external module {n}")
            continue
        if n in BRIDGE:
            require(core.intersection(graph[n]) <= BRIDGE, f"Provider depends on local module: {n}")
            continue
        if n in FINAL or end.intersection(graph[n]):
            end.add(n)
            endpoint.append(n)
            continue
        size = parts(work, n)[-1].stat().st_size
        if batch and (used + size > cap or len(batch) >= limit):
            result.append(batch)
            batch, used = [], 0
        batch.append(n)
        used += size
    if batch:
        result.append(batch)
    if endpoint:
        result.append(endpoint)
    idx = {n: i for i, layer in enumerate(result) for n in layer}
    require(set(idx) == core and len(idx) == sum(map(len, result)), "Wrong layer coverage")
    for n, i in idx.items():
        require(all(idx[d] <= i for d in graph[n] if d in core), f"Late dependency of {n}")
    return result


def plan_text(layers):
    return "".join(f"{i} {n}\n" for i, names in enumerate(layers) for n in names)


def receipt(work, graph, versions, source, hashes, convert):
    """Recheck producer receipts and their outputs before signing the layer log."""
    out = []
    for n in sorted(graph):
        path = Path(*n.split(".")).with_suffix(".lean")
        inputs = source(n).read_text()
        text = (work / "src" / path).read_text()
        require((sha256(inputs.encode()).hexdigest(), sha256(text.encode()).hexdigest()) ==
                hashes[n] and convert(n, inputs) == text, f"Source changed: {n}")
        logs = work / "log"
        report = logs / (n + ".log")
        ok = logs / (n + ".ok")
        objects = parts(work, n)
        payload = [*objects, report, *compiler_parts(objects[0])]
        require(all(p.resolve() == p for p in [*payload, ok]), f"Link in checked paths for {n}")
        require(json.loads(ok.read_text()) == [versions[n][0], *map(file_hash, payload)],
                f"Product changed for {n}")
        issue = validate_log(n, path, text, report.read_text())
        require(not issue, f"Invalid audit log of {n}: {issue}")
        out.append(f"{file_hash(ok)}  {n}\n")
    return "".join(out)


def check_manifest(work, proof, root, graph, versions, order):
    data = json.loads(proof)
    require(data["modules"] == len(graph) and data["roots"] == {root: versions[root][0]},
            "Expected the complete M5 build")
    require((work / "success.json").read_text() == proof and
            json.loads((work / "graph.json").read_text()) == graph and
            (work / "modules.txt").read_text().splitlines() == order, "Changed build evidence")
    require(set(data["evidence"]) == {"environment.json", "sources.tsv", "modules.txt", "graph.json",
                                      "foundation.sha256", "foundation-ir.sha256"}, "Incomplete evidence manifest")
    for p, digest in data["evidence"].items():
        require(file_hash(work / p) == digest, f"Changed evidence file: {p}")


def parse_layer(report, i, size, last):
    lines = report.splitlines()
    result = MARKER.fullmatch(lines[-1]) if lines else None
    require(result is not None and sum(bool(MARKER.fullmatch(s)) for s in lines) == 1,
            f"Missing or duplicate terminal marker in layer {i}")
    k, count, verified, proofs, omitted, aliases = map(int, result.groups())
    require((k, count) == (i, size) and verified >= proofs and aliases <= proofs and
            not any(x in report.lower() for x in ["warning:", "error:", "uncaught exception"]),
            f"Unexpected replay summary in layer {i}")
    require(lines.count("M5 common-program endpoint checks passed.") == int(last),
            f"Wrong endpoint status in layer {i}")
    require(lines.count("M5 signature controls passed.") == 1, "Missing negative controls")
    routes = [s[6:] for s in lines if s.startswith("ROUTE ")]
    require(len(routes) == len(set(routes)), f"Duplicate proof dependency in layer {i}")
    return dict(layer=i, modules=count, declarations=verified, theorems=proofs,
                omitted=omitted, aliases=aliases, routes=routes)


def verify(work, native, deps, lean, search, guard, graph, versions, source, source_hash, convert):
    # check-m5 holds the build lock throughout. Probes never enter this path.
    root = "Verification.M5Audit"
    start = stamp()
    proof = (work / "success.json").read_text()
    order = (work / "modules.txt").read_text().splitlines()
    check_manifest(work, proof, root, graph, versions, order)
    scripts = [Path("Verification") / n for n in ("M5Replay.lean", "m5_replay.py", "guard",
               "m5_receipt.py", "audit_log.py", "lean_source.py")]
    scripts += [Path("Integration/LogSquared") / n for n in ("check-m5", "module_adapter.py")]
    tools = {str(p): file_hash(p) for p in scripts}
    require(json.loads(proof)["tools"] == tools, "Build scripts differ from the replay tools")
    require(FINAL <= graph.keys(), "Missing joint endpoint")
    layers = partition(work, graph, order)
    require(FINAL <= set(layers[-1]), "Split endpoint")
    plan = work / "layers.txt"
    plan.write_text(plan_text(layers))
    logs = work / "replay"
    logs.mkdir(exist_ok=True)
    checked = []
    for i, names in enumerate(layers):
        print(stamp(), f"Replaying layer {i + 1}/{len(layers)} ({len(names)} modules).", flush=True)
        log = logs / f"{i:02}.log"
        require(plan.read_text() == plan_text(layers), "Changed layer plan")
        cmd = [guard, "env", "LEAN_PATH=" + search, lean, "-j2", "-s131072",
               "-DwarningAsError=true", "--run", "Verification/M5Replay.lean", work, "--slice", str(i)]
        while True:
            with log.open("w") as f:
                run = subprocess.run(cmd, env=dict(os.environ, GI_GIB="12",
                                     GI_AUDIT_TAG=f"M5Replay.{i:02}"), stdout=f, stderr=subprocess.STDOUT)
            report = log.read_text()
            if run.returncode and "Build slots or memory reservations occupied" in report:
                continue
            require(run.returncode == 0, f"Failed replay, see {log}")
            break
        row = parse_layer(report, i, len(names), i + 1 == len(layers))
        checked.append(dict(row, log=file_hash(log)))
        print(stamp(), report.splitlines()[-1], flush=True)
    paths = [s for item in checked for s in item["routes"]]
    require(len(paths) == len(set(paths)) == 29, "Incomplete route checks")
    print(stamp(), "Rechecking the inputs and receipts.", flush=True)
    require((work / "foundation.sha256").read_text() == external_manifest(native, deps, lean)[0],
            "Changed dependencies during replay")
    require((work / "foundation-ir.sha256").read_text() ==
            external_manifest(native, deps, lean, signatures=True)[0],
            "Changed library signatures during replay")
    local_layout(work, native, graph)
    records = work / "products.sha256"
    records.write_text(receipt(work, graph, versions, source, source_hash, convert))
    check_manifest(work, proof, root, graph, versions, order)
    require(plan.read_text() == plan_text(layers), "Changed layer membership")
    require(tools == {str(p): file_hash(p) for p in scripts}, "Verification scripts changed")
    for i, row in enumerate(checked):
        require(row["log"] == file_hash(logs / f"{i:02}.log"), "Changed replay log")
    totals = {k: sum(row[k] for row in checked) for k in
              ("modules", "declarations", "theorems", "omitted", "aliases")}
    final = dict(started=start, checked=stamp(), build=file_hash(work / "success.json"),
                 plan=file_hash(plan), products=file_hash(records), tools=tools,
                 layers=checked, totals=totals)
    (work / "replayed.json").write_text(json.dumps(final, indent=2) + "\n")
    print(stamp(), "Complete M5 kernel replay and endpoint checks passed.", totals, flush=True)
