#!/usr/bin/env python3
"""Check the origin of the external inputs to the isolated M5 build.

This tool reads existing checkouts and caches. It does not download or
execute build instructions from an upstream repository. Archive identity
and re-elaboration of Lean declarations are different checks.
"""
import argparse
from collections import Counter
from datetime import datetime, timezone
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
from lean_source import code_only
from m5_receipt import file_hash

ROOT = Path(__file__).resolve().parents[1]
CACHE = {
    "cfsg": "3d9b94948a91d4e99531163b10025b753484a8d7e7781b2d757a5cc06646b67c",
    "tau": "6e6ade47a5284895d67b0cbb49dd05f08d032aed0cc22d53250253ee48bc0716",
}
REV = {
    "Workspace": "e8619b6f6d1ec3be87b79aa1de09359e856e51aa",
    "Maroti": "024b9e6b063e6f74f60025cf52f70a0578f1eca0",
}
FRESH = "Workspace.Impl.FreshHier"
BEFORE = "2c9481a6ea7356cad21a45db6cdb8a0f0f7f58ce1d9419e2748f3b0b9ebebd00"
AFTER = "570ae8aee8a81f0e269d59243fc9acd807e73de4414b53cad08b0b8d8967d46f"
PATCH = ROOT / "Integration/LogSquared/FreshHier.patch"
TYPES = (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig")
ORIGINS = ("CFSG", "Certificates", "TauCeti")
ENTRY = "Workspace.Degree.StringFinal"


def require(ok, why):
    if not ok:
        raise RuntimeError(why)


def stamp():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def table_path(dest, tag):
    return dest / (tag + ".tsv")


def save(dest, tag, data):
    (dest / (tag + ".json")).write_text(json.dumps(data, sort_keys=True, indent=2) + "\n")
    print(stamp(), tag, "passed", data.get("modules"), flush=True)


def checked(path):
    require(path.is_file() and path.resolve() == path, f"Invalid local file: {path}")
    return file_hash(path)


def components(lib, key):
    return [checked(lib / (key + ext)) for ext in TYPES]


def module_list(lib, roots):
    return sorted(p.relative_to(lib).with_suffix("").as_posix()
                  for k in roots for p in (lib / k).rglob("*.olean"))


def archive_check(a):
    dest, lib = a.evidence, a.lib
    start = stamp()
    (dest / "archives.json").unlink(missing_ok=True)
    files = module_list(lib, ORIGINS)
    # Check the recursive proof certificates first.
    files.sort(key=lambda k: not k.startswith("Certificates/Kernel/Misc/"))
    wanted = set(files)
    index = {}
    for name in CACHE:
        source = getattr(a, name)
        require(checked(source) == CACHE[name], f"Changed {name} index")
        with source.open() as f:
            for raw in f:
                dep, key, art = json.loads(raw)
                if key not in wanted:
                    continue
                require(key not in index and re.fullmatch(r"[0-9a-f]{16}\.ltar", art)
                        and re.fullmatch(r"[0-9a-f]{16}", dep), f"Invalid entry for {key}")
                index[key] = (dep, art)
    require(len(wanted) > 0 and set(index) == wanted, "Incomplete local cache index")
    tool = a.leantar
    version = subprocess.check_output([tool, "--help"], stderr=subprocess.STDOUT,
                                      text=True).splitlines()[0]
    results = table_path(dest, "archives")
    print(start, "Re-extracting", len(files), "archives", version, flush=True)
    with results.open("w") as out:
        for i in range(0, len(files), 96):
            batch = files[i:i+96]
            with TemporaryDirectory(dir=dest) as d:
                tmp = Path(d)
                jobs, packed = [], {}
                for k in batch:
                    dep, art = index[k]
                    archive = a.archives / art
                    packed[k] = checked(archive)
                    bases = [str((tmp / rel / k).parent) for rel in ("lib", "ir")]
                    for v in bases:
                        Path(v).mkdir(exist_ok=True, parents=True)
                    jobs.append(dict(file=str(archive), base=bases, hash=dep))
                subprocess.run([tool, "-x", "--jobs", "1", "-j", "-"], check=True, cwd=tmp,
                               env=dict(os.environ, RUST_MIN_STACK=str(1024**3)),
                               text=True, input=json.dumps(jobs))
                for k in batch:
                    dep, art = index[k]
                    actual = components(lib, k)
                    require(actual == components(tmp / "lib", k), f"Different object: {k}")
                    trace = lib / (k + ".trace")
                    require(json.loads(trace.read_text())["depHash"] == dep and
                            checked(trace) == checked(tmp / "lib" / (k + ".trace")),
                            f"Changed dependency record: {k}")
                    print(k, dep, art, packed[k], *actual, sep="\t", file=out)
            if i % (48*96) == 0:
                print(stamp(), i + len(batch), "/", len(files), batch[-1], flush=True)
    save(dest, "archives", dict(started=start, checked=stamp(), modules=len(files),
         counts=Counter(k.split("/")[0] for k in files), indexes=CACHE, tool=checked(tool),
         version=version, products=checked(results), suffixes=TYPES))


def pinned_tree(folder, key):
    """Read the committed source tree, independent of the current checkout."""
    from io import BytesIO
    import tarfile
    commit = REV[key]
    raw = subprocess.check_output(["git", "-C", folder, "archive", "--format=tar", commit, key])
    with tarfile.open(fileobj=BytesIO(raw), mode="r:") as t:
        tree = {p.name: t.extractfile(p).read() for p in t if p.isfile() and p.name.endswith(".lean")}
    require(tree, f"Missing {key} sources")
    return tree


def upstream(a):
    """Recompute the string-provider closure from the two pinned Git trees."""
    tree = pinned_tree(a.workspace, "Workspace")
    tree.update(pinned_tree(a.maroti, "Maroti"))
    pattern = re.compile(r"^(?:(?:public|meta|private) )*import (?:all )?([\w.]+)", re.M)
    pending, graph, contents = [ENTRY], {}, {}
    while pending:
        name = pending.pop()
        if name in graph:
            continue
        rel = name.replace(".", "/") + ".lean"
        require(rel in tree, f"Missing upstream module {name}")
        text = tree[rel]
        if name == FRESH:
            require(sha256(text).hexdigest() == BEFORE, "Different arithmetic proof input")
            with TemporaryDirectory() as tmp:
                src = Path(tmp) / "FreshHier.lean"
                src.write_bytes(text)
                text = subprocess.check_output(["patch", "--silent", "--fuzz=0", "-f", "-o", "-",
                                                src, PATCH], cwd=tmp)
            require(sha256(text).hexdigest() == AFTER, "Different arithmetic proof patch result")
        code = code_only(text.decode("utf-8"))
        require(re.search(r"^module$", code, re.M) and
                not re.search(r"\b(sorry|admit|axiom|implemented_by|unsafe|native_decide)\b", code),
                f"Review the module or source markers in {name}")
        edges = list(dict.fromkeys(pattern.findall(code)))
        graph[name] = edges
        pending.extend(d for d in edges if d.split(".")[0] in REV)
        contents[name] = text
    require(FRESH in graph and len(graph) == 2453, "Wrong solver closure")
    return graph, contents


def local_checks():
    results = {}
    for file in ("graphiso-check", "cfsg-check", "tauceti-check"):
        cmd = ROOT / "Verification" / file
        results[file] = dict(tool=checked(cmd), result=subprocess.check_output(
            [cmd], cwd=ROOT, text=True).strip())
    home = ROOT / "External/GraphIsomorphismLog2"
    manifest = home / "UPSTREAM.sha256"
    require(checked(manifest) == "16080ba79f1c10060398e31f7722a41a9074fab0fc69fd929a3b34f6930b52c4",
            "Different compiler source manifest")
    subprocess.run(["sha256sum", "--quiet", "-c", manifest], check=True, cwd=home)
    results["compiler"] = checked(manifest)
    return results


def solver_check(a):
    start = stamp()
    dest = a.evidence
    (dest / "solver.json").unlink(missing_ok=True)
    graph, sources = upstream(a)
    source_modules = sorted(n.replace(".", "/") for n in graph)
    require(module_list(a.lib, REV) == source_modules, "Wrong solver object list")
    products = table_path(dest, "solver")
    built = {n: [d for d in deps if d in graph] for n, deps in graph.items()}
    order = list(TopologicalSorter(built).static_order())
    warnings = 0
    with products.open("w") as table:
        for n in order:
            key = n.replace(".", "/")
            digests = components(a.lib, key)
            done = a.reports / (n + ".done")
            log = a.reports / (n + ".log")
            require(done.read_text().strip() == digests[0], f"Missing solver receipt for {n}")
            s = log.read_text()
            require("error:" not in s.lower() and "declaration uses " not in s, f"Bad log: {n}")
            warnings += s.lower().count("warning:")
            print(key, sha256(sources[n]).hexdigest(), checked(log), *digests, sep="\t", file=table)
    imports = dest / "solver-graph.json"
    imports.write_text(json.dumps(graph, sort_keys=True) + "\n")
    save(dest, "solver", dict(started=start, checked=stamp(), modules=len(graph), warnings=warnings,
         sources=REV, patch=checked(PATCH), patchInput=BEFORE, patchOutput=AFTER,
         counts=Counter(n.split(".")[0] for n in graph), products=checked(products),
         graph=checked(imports), suffixes=TYPES, local=local_checks()))


def compare(work, dest, preview):
    """Compare every mounted upstream component with its independent record."""
    sources = {}
    objects = {}
    for tag in ("solver", "archives"):
        evidence = dest / (tag + ".json")
        data = json.loads(evidence.read_text())
        products = table_path(dest, tag)
        require(checked(products) == data["products"] and tuple(data["suffixes"]) == TYPES,
                f"Changed {tag} product list")
        count = 0
        for row in products.read_text().splitlines():
            fields = row.split("\t")
            require(len(fields) == (8 if tag == "solver" else 9), f"Malformed {tag} record")
            key = fields[0]
            require(key not in objects, f"Repeated module {key}")
            objects[key] = fields[-5:]
            count += 1
        require(data["modules"] == count, f"Missing {tag} record")
        if tag == "solver":
            require(data["sources"] == REV and checked(PATCH) == data["patch"] and
                    data["graph"] == checked(dest / "solver-graph.json") and
                    data["local"] == local_checks(), "Changed solver source inputs")
        else:
            require(data["indexes"] == CACHE, "Different archive catalogues")
        sources[tag] = checked(evidence)
    expected = {key + s: h for key, hashes in objects.items() for s, h in zip(TYPES, hashes)}
    selected = set(ORIGINS) | set(REV)
    for suffix in ("foundation.sha256", "foundation-ir.sha256"):
        candidate = work / suffix
        if preview and not candidate.exists() and suffix == "foundation-ir.sha256":
            # Preview only. The final proof must include the complete manifest.
            arch = json.loads((work / "environment.json").read_text())
            lib = Path(arch["native"])
            for path in list(expected):
                require(path.endswith(".ir.sig") and checked(lib / path) == expected.pop(path),
                        f"Wrong compiler signature: {path}")
            continue
        with candidate.open() as f:
            for line in f:
                h, label = line.rstrip().split("  ", 1)
                if label.split("/")[0] in selected:
                    require(expected.pop(label, None) == h, f"Unaccounted library object: {label}")
    require(not expected, f"Missing {len(expected)} mounted objects")
    return sources, len(objects)


def bind(a):
    dest, work = a.evidence, a.work
    require(str(a.lib) == json.loads((work / "environment.json").read_text())["native"],
            "Different mounted library")
    if a.preview:
        _, n = compare(work, dest, True)
        print(stamp(), "Preview only. Matched", n, "external modules.", flush=True)
        return
    (dest / "bind.json").unlink(missing_ok=True)
    build = work / "success.json"
    proof = json.loads(build.read_text())
    replay = work / "replayed.json"
    require(json.loads(replay.read_text())["build"] == checked(build), "Missing completed replay")
    for label in ("environment.json", "foundation.sha256", "foundation-ir.sha256"):
        require(checked(work / label) == proof["evidence"][label], f"Changed input {label}")
    sources, n = compare(work, dest, False)
    save(dest, "bind", dict(modules=n, checked=stamp(), sources=sources, build=checked(build),
         replay=checked(replay), checker=checked(Path(__file__).resolve())))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=("archives", "solver", "bind"))
    p.add_argument("lib", type=Path)
    p.add_argument("--preview", action="store_true", help="test the binding before build completion")
    p.add_argument("evidence", type=Path)
    for k in ("cfsg", "tau", "leantar", "archives", "workspace", "maroti", "reports", "work"):
        p.add_argument("--" + k, type=Path)
    a = p.parse_args()
    a.evidence.mkdir(exist_ok=True, parents=True)
    for k, v in vars(a).items():
        if isinstance(v, Path):
            setattr(a, k, v.resolve(strict=True))
    needs = {"archives": ["cfsg", "tau", "leantar", "archives"],
             "solver": ["workspace", "maroti", "reports"], "bind": ["work"]}
    for k in needs[a.mode]:
        if getattr(a, k) is None:
            p.error(f"--{k} is required for {a.mode}")
    if a.mode == "archives":
        archive_check(a)
    elif a.mode == "solver":
        solver_check(a)
    else:
        bind(a)


if __name__ == "__main__":
    main()
