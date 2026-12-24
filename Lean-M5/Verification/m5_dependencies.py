#!/usr/bin/env python3
"""Kernel-check the existing solver or external source products, keeping the M5 cache."""

from argparse import ArgumentParser
from graphlib import TopologicalSorter
from hashlib import sha256
import fcntl
from pathlib import Path
import json
import os
import re
import subprocess
import sys

sys.dont_write_bytecode = True
from m5_foundation import REV, components, checked, require, stamp
from m5_receipt import file_hash

ROOT = Path(__file__).resolve().parents[1]
GUARD = ROOT / "Verification/guard"
KERNEL = ROOT / "Verification/M5Replay.lean"
KEYS = ("modules", "declarations", "theorems", "omitted", "aliases")


def stable(data):
    return sha256(json.dumps(data, sort_keys=True).encode()).hexdigest()


def relative(n):
    require(re.fullmatch(r"\w+(?:\.\w+)*", n), f"Invalid module name {n}")
    return n.replace(".", "/")


def solver_graph(evidence, lib):
    meta = json.loads((evidence / "solver.json").read_text())
    tsv = evidence / "solver.tsv"
    graph = evidence / "solver-graph.json"
    require(meta["sources"] == REV and meta["products"] == checked(tsv) and
            meta["graph"] == checked(graph), "Solver manifest changed")
    edges = json.loads(graph.read_text())
    records = {}
    for line in tsv.read_text().splitlines():
        key, _, _, *hashes = line.split("\t")
        n = key.replace("/", ".")
        require(relative(n) == key and n in edges and n not in records, f"Unexpected row {key}")
        require(components(lib, key) == hashes, f"Solver input changed at {key}")
        records[n] = hashes
    require(set(records) == set(edges) and len(records) == meta["modules"], "Missing solver input")
    return edges, records


def source_graph(work, lib):
    ready = json.loads((work / "success.json").read_text())
    graph = work / "graph.json"
    require(file_hash(graph) == ready["evidence"]["graph.json"], "Project graph changed")
    selected = {n: deps for n, deps in json.loads(graph.read_text()).items()
                if n == "GraphIso" or n.startswith(("GraphIso.", "Workspace.Turing."))}
    records = {}
    for n in selected:
        key = relative(n)
        hashes = components(lib, key)
        ok = json.loads((work / "log" / (n + ".ok")).read_text())
        require(ok[1:4] + ok[5:] == hashes, f"Changed external source product {n}")
        records[n] = hashes
    require(any(n.startswith("GraphIso.") for n in selected) and
            any(n.startswith("Workspace.Turing.") for n in selected), "Missing external sources")
    return selected, records


def batches(edges, lib, mb):
    order = TopologicalSorter({n: [x for x in ds if x in edges] for n, ds in edges.items()})
    groups = [[]]
    total = 0
    for n in order.static_order():
        size = (lib / (relative(n) + ".olean.private")).stat().st_size
        if total + size > mb * 1024**2 and groups[-1]:
            groups.append([])
            total = 0
        groups[-1].append(n)
        total += size
    return groups


def parse(report, kind, index, names):
    rows = report.splitlines()
    prefix = "SOLVER" if kind == "solver" else "SOURCES"
    marker = re.compile(prefix + r" layer (\d+) modules (\d+) verified (\d+) proofs (\d+) omitted (\d+) aliases (\d+)")
    match = rows and marker.fullmatch(rows[-1])
    require(match and sum(bool(marker.fullmatch(s)) for s in rows) == 1 and
            not any(t in report.lower() for t in ("error:", "warning:", "uncaught exception")),
            f"Invalid output for {kind} layer {index}")
    k, *counts = map(int, match.groups())
    require(k == index and counts[0] == len(names) and counts[1] >= counts[2] >= counts[4],
            f"Incorrect replay counts in layer {index}")
    return dict(zip(KEYS, counts))


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("kind", choices=("solver", "source"))
    ap.add_argument("--work", type=Path, required=True)
    ap.add_argument("--evidence", type=Path, required=True)
    ap.add_argument("--mb", type=int, default=270)
    ap.add_argument("--gib", type=int, default=12, choices=(6, 8, 12))
    ap.add_argument("--resume", action="store_true")
    args = ap.parse_args()
    work, evidence = args.work.resolve(), args.evidence.resolve()
    os.chdir(ROOT)
    env = json.loads((work / "environment.json").read_text())
    lean = (work / "lean").read_text().strip()
    require(subprocess.check_output([lean, "--version"], text=True).strip() == env["lean"],
            "Changed toolchain")
    is_solver = args.kind == "solver"
    lib = Path(env["native"]) if is_solver else work / "lib"
    require(lib.name == "lib" and lib.resolve() == lib and args.mb > 0, "Wrong build path or size")
    search = env["search"].split(os.pathsep)
    require(search[0] == str(work / "lib"), "Unexpected isolated search path")
    search[0] = str(lib)
    dest = evidence / (args.kind + "-kernel")
    dest.mkdir(exist_ok=True)
    lock = (dest / "run.lock").open("a")
    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    receipt = dest / "checked.json"
    receipt.unlink(missing_ok=True)
    started = stamp()

    def inputs():
        edges, products = solver_graph(evidence, lib) if is_solver else source_graph(work, lib)
        return edges, dict(kind=args.kind, count=len(edges), graph=stable(edges), products=stable(products),
                          kernel=checked(KERNEL), checker=checked(Path(__file__).resolve()),
                          toolchain=env["lean"], search=search,
                          foundation=checked(work / "foundation.sha256"),
                          executable=checked(work / "foundation-ir.sha256"))

    print(started, "Checking", args.kind, "library manifests.", flush=True)
    graph, context = inputs()
    layers = batches(graph, lib, args.mb)
    plan = dest / "plan.txt"
    plan.write_text("".join(f"{k} {n}\n" for k, row in enumerate(layers) for n in row))
    context["plan"] = checked(plan)
    print(stamp(), "Modules", len(graph), "layers", list(map(len, layers)), flush=True)
    results = []
    for i, row in enumerate(layers):
        log = dest / f"{i:02}.log"
        ok = dest / f"{i:02}.json"
        key = stable([context, i])
        cached = args.resume and log.exists() and ok.exists() and json.loads(ok.read_text()) == [key, checked(log)]
        if not cached:
            ok.unlink(missing_ok=True)
            with log.open("w") as output:
                cmd = [GUARD, "env", "LEAN_PATH=" + os.pathsep.join(search), lean,
                       "-j2", "-s131072", "-DwarningAsError=true", "--run", "Verification/M5Replay.lean",
                       lib.parent, "--" + args.kind, str(i), plan]
                status = subprocess.run(cmd, env=dict(os.environ, GI_GIB=str(args.gib),
                    GI_AUDIT_TAG=f"dependency-{args.kind}-{i}"), stdout=output, stderr=subprocess.STDOUT)
            require(status.returncode == 0, f"See {log}")
        counts = parse(log.read_text(), args.kind, i, row)
        digest = checked(log)
        ok.write_text(json.dumps([key, digest]) + "\n")
        results.append(dict(counts, log=digest))
        print(stamp(), i, "cached" if cached else "checked", counts, flush=True)
    require(dict(inputs()[1], plan=checked(plan)) == context, "Library inputs changed during replay")
    totals = {k: sum(item[k] for item in results) for k in KEYS}
    require(totals["modules"] == len(graph) and totals["theorems"] > 0, "Incomplete coverage")
    for i, r in enumerate(results):
        require(checked(dest / f"{i:02}.log") == r["log"], "Changed layer log")
    receipt.write_text(json.dumps(dict(started=started, checked=stamp(), context=context,
        layers=results, totals=totals), sort_keys=True, indent=2) + "\n")
    print(stamp(), args.kind, "kernel replay passed", totals, flush=True)


if __name__ == "__main__":
    main()
