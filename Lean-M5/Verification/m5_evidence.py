#!/usr/bin/env python3
"""Inspect progress or collect checked evidence from an isolated incremental run."""
import argparse
from collections import Counter
import fcntl
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from m5_dependencies import KEYS, parse, relative, solver_graph, source_graph, stable
from m5_foundation import compare, require
from m5_receipt import TARGETS, external_manifest, file_hash, validate_log
from m5_replay import parse_layer, partition, plan_text

ROOT = Path(__file__).resolve().parents[1]
AUDIT = "Verification.M5Audit"


def read(path):
    return json.loads(path.read_text())


def progress(work, evidence):
    """An attempt counter is diagnostic only. It never emits a success claim."""
    modules = set((work / "modules.txt").read_text().splitlines())
    events = (work / "build.tsv").read_text().splitlines()
    status = {}
    for line in events:
        fields = line.split("\t")
        if len(fields) == 4 and fields[-1] in modules:
            status[fields[-1]] = fields[1]
    print("Last recorded event", events[-1] if events else "(none)")
    print("Latest observations across attempts", dict(Counter(status.values())),
          "unseen", len(modules - status.keys()), "planned", len(modules))
    print("Joint build receipt", (work / "success.json").exists(),
          "project replay receipt", (work / "replayed.json").exists())
    for root in [work / "replay", evidence / "solver-kernel", evidence / "source-kernel"]:
        paths = sorted(root.glob("[0-9][0-9].log"))
        if paths:
            rows = paths[-1].read_text().splitlines()
            print(paths[-1], rows[-1] if rows else "(started)")
    print("These counters can include older attempts. Only checked receipts establish coverage.")


def totals(rows):
    return {k: sum(row[k] for row in rows) for k in KEYS}


def segment(directory, i, digest):
    p = directory / f"{i:02}.log"
    report = p.read_text()
    require(file_hash(p) == digest, f"Layer {i} log changed in {directory}")
    return report


def project(work, build, archive):
    result = read(work / "replayed.json")
    require(result["build"] == file_hash(work / "success.json"), "Stale project replay")
    require(result["tools"] == build["tools"], "Changed tools between compilation and replay")
    for name, digest in result["tools"].items():
        require(file_hash(Path(name)) == digest, f"Changed replay tool {name}")
    order = (work / "modules.txt").read_text().splitlines()
    graph = read(work / "graph.json")
    layers = partition(work, graph, order)
    require(len(graph) == build["modules"] and set(build["roots"]) == {AUDIT},
            "Wrong audit root or number of modules")
    require((work / "layers.txt").read_text() == plan_text(layers) and
            result["plan"] == file_hash(work / "layers.txt") and
            result["products"] == file_hash(work / "products.sha256"), "Changed project plan or products")
    require(len(layers) == len(result["layers"]), "Incomplete project replay")
    log, routes = [], []
    for i, names in enumerate(layers):
        row = result["layers"][i]
        report = segment(work / "replay", i, row["log"])
        require(dict(parse_layer(report, i, len(names), i + 1 == len(layers)), log=row["log"]) == row,
                "Bad project replay entry")
        routes.extend(row["routes"])
        log.append(report)
    require(len(routes) == len(set(routes)) == 29 and totals(result["layers"]) == result["totals"],
            "Incomplete project checks")
    archive["Replay.log"] = "".join(log)
    report = (work / "log" / (AUDIT + ".log")).read_text()
    path = Path("Verification/M5Audit.lean")
    require(not validate_log(AUDIT, path, (work / "src" / path).read_text(), report),
            "Failed audit diagnostics")
    archive["Axioms.log"] = report
    for name in ("success.json", "replayed.json", "layers.txt", "sources.tsv", "products.sha256", "graph.json"):
        archive[name] = (work / name).read_text()
    return result


def unchanged(work):
    sources = (work / "sources.tsv").read_text().splitlines()[1:]
    objects = {}
    for line in (work / "products.sha256").read_text().splitlines():
        h, n = line.split("  ")
        require(n not in objects, f"Repeated project object {n}")
        objects[n] = h
    require(set(objects) == set(read(work / "graph.json")) and len(sources) == len(objects),
            "Wrong source inventory")
    for line in sources:
        n, raw, compiled = line.split("\t")
        path = Path(relative(n) + ".lean")
        src = path
        if n == "GraphIso" or n.startswith("GraphIso."):
            src = Path("External/graph-iso-lean") / path
        elif n.startswith("Workspace.Turing."):
            src = Path("External/GraphIsomorphismLog2") / path
        require(file_hash(src) == raw and file_hash(work / "src" / path) == compiled,
                f"Source changed since replay: {n}")
        ok = work / "log" / (n + ".ok")
        require(file_hash(ok) == objects.pop(n), f"Changed module receipt {n}")
        base = work / "lib" / relative(n)
        files = [Path(str(base) + s) for s in (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig")]
        files.insert(3, work / "log" / (n + ".log"))
        require([file_hash(p) for p in files] == read(ok)[1:], f"Changed product {n}")


def dependency(work, evidence, kind, archive):
    d = evidence / (kind + "-kernel")
    record = read(d / "checked.json")
    env = read(work / "environment.json")
    lib = Path(env["native"]) if kind == "solver" else work / "lib"
    graph, products = (solver_graph(evidence, lib) if kind == "solver" else source_graph(work, lib))
    search = env["search"].split(os.pathsep)
    search[0] = str(lib)
    plan = d / "plan.txt"
    context = dict(kind=kind, count=len(graph), graph=stable(graph), products=stable(products),
                   kernel=file_hash(Path("Verification/M5Replay.lean")),
                   checker=file_hash(Path("Verification/m5_dependencies.py")),
                   toolchain=env["lean"], search=search, foundation=file_hash(work / "foundation.sha256"),
                   executable=file_hash(work / "foundation-ir.sha256"), plan=file_hash(plan))
    require(context == record["context"], f"{kind} inputs do not match replay")
    layers = [[] for _ in record["layers"]]
    offsets = {}
    for line in plan.read_text().splitlines():
        i, name = line.split()
        k = int(i)
        require(name in graph and name not in offsets and 0 <= k < len(layers), "Invalid dependency plan")
        offsets[name] = k
        layers[k].append(name)
    require(set(offsets) == set(graph) and all(layers) and
            all(offsets[x] <= offsets[n] for n, deps in graph.items() for x in deps if x in graph),
            "Missing or delayed dependency")
    logs = []
    for i, names in enumerate(layers):
        row = record["layers"][i]
        report = segment(d, i, row["log"])
        require(dict(parse(report, kind, i, names), log=row["log"]) == row,
                f"Bad {kind} replay entry")
        logs.append(report)
    require(totals(record["layers"]) == record["totals"], "Wrong library counts")
    archive[kind + "-kernel.log"] = "".join(logs)
    archive[kind + "-kernel.json"] = (d / "checked.json").read_text()
    archive[kind + "-plan.txt"] = plan.read_text()
    return record["totals"]


def build_log(work, build, package):
    """Check the successful attempt, retaining all earlier compilation events."""
    table = (work / "build.tsv").read_text()
    lines = table.splitlines()
    modules = (work / "modules.txt").read_text().splitlines()
    events = [r.split("\t") for r in lines[-len(modules):]]
    require(len(events) == len(modules) == build["modules"] and
            all(len(row) == 4 and row[1] in {"OK", "cached"} for row in events) and
            {r[3] for r in events} == set(modules), "Incomplete final compilation event list")
    cached = sum(row[1] == "cached" for row in events)
    require(cached == build["reused"], "Compilation reuse count differs from build receipt")
    # Reusing a product on a later attempt must not hide a dependency that
    # was rebuilt more recently than its already-compiled consumer.
    graph = read(work / "graph.json")
    compiled = {}
    for i, line in enumerate(lines):
        _, status, _, module = line.split("\t")
        if status == "OK":
            compiled[module] = i
    require(graph.keys() <= compiled.keys(), "Missing original compilation events")
    for name, deps in graph.items():
        for dep in deps:
            require(compiled[dep] < compiled[name], f"Dependency {dep} postdates consumer {name}")
    package["Compilation.tsv"] = "utc\tresult\tseconds\tmodule\n" + table
    output = [
        f"Lean verification root {AUDIT}",
        f"First recorded module event {lines[0].split()[0]}",
        f"Final build receipt {build['checked']}",
        f"Final pass {len(events)} modules, {cached} cached, {len(events)-cached} compiled",
        f"Distinct source modules by library {dict(sorted(Counter(n.split('.')[0] for n in modules).items()))}",
        "The compilation table retains all attempts. The final pass occupies its last "
        f"{len(events)} entries.",
        "Every module has a compilation event after the last compilation of every direct local import.",
        "Compiler messages from the accepted products follow in dependency order.",
        "The final axiom reports are also available separately in M5-Axioms.log.",
    ]
    for n in modules:
        report = (work / "log" / (n + ".log")).read_text().strip()
        if report:
            output.extend(["", n, report])
    package["Build.log"] = "\n".join(output) + "\n"


def interface(work, package):
    """Inspect the verified theorem from an importing Lean module."""
    path = Path("Verification/M5Interface.lean")
    source = path.read_text()
    env = read(work / "environment.json")
    lean = (work / "lean").read_text().strip()
    cmd = ["Verification/guard", "env", "LEAN_PATH=" + env["search"], lean, "-j2",
           "-s131072", "-DwarningAsError=true", str(path)]
    result = subprocess.run(cmd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            env=dict(os.environ, GI_GIB="12"))
    require(result.returncode == 0, "Interface check failed: " + result.stdout[-1200:])
    require(source == path.read_text() and
            not validate_log("Verification.M5Interface", path, source, result.stdout),
            "Unexpected interface diagnostics")
    package["Interface.log"] = result.stdout
    package["Interface.sha256"] = file_hash(path) + "  " + str(path) + "\n"


def paths(work, package):
    """Distinguish declaration-value dependencies from mere module imports."""
    path = Path("Verification/M5Paths.lean")
    h = file_hash(path)
    cmd = ["Verification/guard", (work / "lean").read_text().strip(), "-j2", "-s131072",
           "-DwarningAsError=true", "--run", str(path), str(work / "lib"), str(work / "modules.txt")]
    result = subprocess.run(cmd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            env=dict(os.environ, GI_GIB="4"))
    require(result.returncode == 0 and file_hash(path) == h and
            result.stdout.endswith("Checked 9 roots and 51 selected dependencies.\n"),
            "Declaration path check failed: " + result.stdout[-1200:])
    package["Paths.log"] = result.stdout
    package["Paths.sha256"] = h + "  " + str(path) + "\n"


def collect(work, ev):
    package = {}
    build = read(work / "success.json")
    for label, digest in build["evidence"].items():
        require(file_hash(work / label) == digest, f"Changed build metadata: {label}")
    replay = project(work, build, package)
    unchanged(work)
    print("Validated project sources, audit and replay", replay["totals"], flush=True)
    bound = read(ev / "bind.json")
    src, count = compare(work, ev, False)
    require(bound["sources"] == src and count == bound["modules"] and
            bound["checker"] == file_hash(Path("Verification/m5_foundation.py")) and
            bound["build"] == replay["build"] and bound["replay"] == file_hash(work / "replayed.json"),
            "Different external foundation")
    for name in ("archives.json", "solver.json", "bind.json"):
        package[name] = (ev / name).read_text()
    deps = {k: dependency(work, ev, k, package) for k in ("source", "solver")}
    require(build["modules"] == deps["source"]["modules"] + replay["totals"]["modules"],
            "Project and external source coverage do not add up")
    require(count == deps["solver"]["modules"] + read(ev / "archives.json")["modules"],
            "Solver and archive inventory disagree")
    print("Checking the mounted dependencies against the replay receipts.", flush=True)
    env = read(work / "environment.json")
    search_dirs = env["search"].split(os.pathsep)
    require(search_dirs[0] == str(work / "lib"), "Wrong project library")
    lean = (work / "lean").read_text().strip()
    for name, sig in (("foundation.sha256", False), ("foundation-ir.sha256", True)):
        manifest = external_manifest(Path(env["native"]), search_dirs[1:], lean, signatures=sig)[0]
        require(manifest == (work / name).read_text(), f"Changed mounted dependencies: {name}")
    build_log(work, build, package)
    interface(work, package)
    paths(work, package)
    package["modules.txt"] = (work / "modules.txt").read_text()
    package["solver-graph.json"] = (ev / "solver-graph.json").read_text()
    package["solver.tsv"] = (ev / "solver.tsv").read_text()
    completed = max(replay["checked"], bound["checked"],
                    *(read(ev / (n + "-kernel/checked.json"))["checked"] for n in deps))
    summary = dict(lean=env["lean"], root=AUDIT,
                   signatureReports=len(TARGETS), buildModules=build["modules"],
                   reusedOnLastRun=build["reused"], project=replay["totals"], **deps,
                   libraryArchiveComparison=read(ev / "archives.json")["counts"],
                   premise="GI.CFSG", projectReplayUTC=replay["checked"], completedUTC=completed,
                   scope="Kernel replay of the project, source modules and string solver. "
                         "Archive comparison of CFSG, Certificates and TauCeti. "
                         "Other imported libraries and the Lean toolchain remain trusted.")
    package["Summary.json"] = json.dumps(summary, indent=2) + "\n"
    return package


def main():
    os.chdir(ROOT)
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--work", type=Path, default=Path(".lake/m5-isolated"))
    p.add_argument("--evidence", type=Path, default=Path(".lake/m5-foundation"))
    p.add_argument("--out", type=Path)
    p.add_argument("--progress", action="store_true")
    a = p.parse_args()
    work, ev = (s.resolve(strict=True) for s in (a.work, a.evidence))
    if a.progress:
        require(a.out is None, "Progress reports cannot be exported as receipts")
        progress(work, ev)
        return
    locks = []
    for name in (work / "build.lock", ev / "solver-kernel/run.lock", ev / "source-kernel/run.lock"):
        lock = name.open("r")
        fcntl.flock(lock, fcntl.LOCK_SH | fcntl.LOCK_NB)
        locks.append(lock)
    package = collect(work, ev)
    print(package["Summary.json"], end="")
    if a.out:
        a.out.mkdir(exist_ok=True, parents=True)
        with tempfile.TemporaryDirectory(dir=a.out) as tmp:
            for n, text in package.items():
                (Path(tmp) / ("M5-" + n)).write_text(text)
            files = sorted(Path(tmp).iterdir())
            index = Path(tmp) / "M5-Checksums.sha256"
            index.write_text("".join(f"{file_hash(f)}  {f.name}\n" for f in files))
            for f in files + [index]:
                f.replace(a.out / f.name)


if __name__ == "__main__":
    main()
