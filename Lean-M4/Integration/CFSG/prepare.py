#!/usr/bin/env python3
"""Check the catalogue interface and optionally prepare a fresh native Lean project."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CFSG = "b74053fde8c09f763d5537cedc5270ef8a8676b0"
TAU = "d91980bdc255e6e50506be147ad9bcb88eb9fcc0"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
LIBRARIES = ("GIModel", "GITheory", "GIReduce", "GIMachine", "Isomorphism")
PROVIDERS = (
    ("CFSG.Milestones.CFSG_exhaustiveness", "CFSG.Milestones.cfsg_exhaustiveness"),
    ("CFSG.RankThree.PartOne.TCB.Sporadic",
     "CFSG.RankThree.PartOne.TCB.nonempty_carrier_mulEquiv_group"),
    ("CFSG.RankThree.PartOne.SPOR.Final", "CFSG.RankThree.PartOne.SPOR.schreierFor_catalog"),
)


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def flat(text):
    return " ".join(text.split())


def between(text, left, right):
    _, found, rest = text.partition(left)
    value, end, _ = rest.partition(right)
    require(found and end, f"Expected {left!r} followed by {right!r}")
    return value


def check_entries(smoke):
    main = (HERE / "Main.lean").read_text()
    imports = [line[7:] for line in main.splitlines() if line.startswith("import CFSG.")]
    require(imports == [module for module, _ in PROVIDERS], "Unexpected provider imports")
    args = " ".join("_root_." + name for _, name in PROVIDERS)
    for name, source in (("enumeration_main", "enumeration_of_catalogue"),
                         ("enumeration_explicit", "enumeration_explicit_of_catalogue"),
                         ("enumeration_run", "enumeration_run_of_catalogue")):
        header = "theorem " + name + " :"
        statement = flat(between(smoke, header, ":=\n  " + source + " "))
        expected = statement + " := " + source + " "
        require(flat(between(smoke, header, "\n\n")) == expected + "exhaustive sporadic schreier",
                f"Unexpected conditional application in {name}")
        require(flat(between(main, header, "\n\n")) == expected + args,
                f"Unexpected statement or provider arguments in {name}")


def compare(upstream, smoke):
    if (upstream / ".git").exists():
        revision = subprocess.check_output(
            ["git", "-C", upstream, "rev-parse", "HEAD"], text=True).strip()
        require(revision == CFSG, f"Expected CFSG commit {CFSG}")
    for line in (HERE / "interfaces.sha256").read_text().splitlines():
        digest, name = line.split("  ")
        require(sha256((upstream / name).read_bytes()).hexdigest() == digest,
                f"Unexpected upstream file {name}")
    subprocess.run([sys.executable, ROOT / "Verification/cfsg-check", "--upstream", upstream],
                   check=True)

    def excerpt(path, start, stop):
        src = (upstream / "CFSG" / (path + ".lean")).read_text()
        return (start + between(src, start, stop)).strip().replace("@[expose] ", "")

    snippets = [
        excerpt("Assembly/Reduction", "abbrev GroupProp ", "variable (C : GroupProp)"),
        excerpt("LocalAnalysis/ComponentClassification/OuterAutomorphisms",
                "noncomputable def inner ", "theorem congr_conj "),
        excerpt("LocalAnalysis/ComponentInitial/KProperPumpUpStatement",
                "def SchreierFor ", "@[expose] def KProperOrdinaryLocalBPumpUp ")
        .replace("CFSG.Assembly.", "").replace("CFSG.ComponentClassification.OuterAutomorphisms.", ""),
    ]
    require("\n\n".join(snippets) in smoke, "Schreier or outer automorphism definitions differ")

    # Translate the pinned theorem headers into explicit binders in the light test.
    args = []
    for (module, name), var in zip(PROVIDERS, ("exhaustive", "sporadic", "schreier")):
        text = (upstream / (module.replace(".", "/") + ".lean")).read_text()
        ns, short = name.rsplit(".", 1)
        decl = between(text, "namespace " + ns + "\n", "end " + ns)
        header = flat(between(decl, "theorem " + short, ":="))
        if header.startswith("("):
            binders, target = header.rsplit(" : ", 1)
            header = "∀ " + binders + ", " + target
        else:
            header = header.removeprefix(": ")
        header = header.replace("CFSG.Blueprint.", "").replace("Blueprint.", "")
        header = header.replace("CFSG.LocalAnalysis.ComponentInitial.", "")
        header = header.replace(": SporadicName)", ": TauCeti.SporadicName)")
        args.append(f"({var} : {header})")
    require(" ".join(args) == flat(between(smoke, "variable ", "include exhaustive")),
            "The light test parameters differ from the upstream signatures")
    print("Matched the three theorem headers and the definitions of Schreier and Outer.")


def project_files(local):
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    packages = manifest["packages"]
    require((ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.36.0"
            and manifest["packagesDir"] == ".lake/packages" and manifest["lakeDir"] == ".lake"
            and all(pkg["type"] == "git" for pkg in packages)
            and packages[0]["name"] == "mathlib" and packages[0]["rev"] == MATHLIB,
            "Expected the Lean 4.36.0 compact project and its pinned Mathlib")
    spec = dict(scope="", configFile="lakefile.toml", manifestFile="lake-manifest.json")
    tau = dict(spec, name="TauCeti", type="git", url="https://github.com/TauCetiProject/TauCeti",
               rev=TAU, inputRev=TAU, subDir=None, inherited=True)
    packages[0]["inherited"] = True
    packages.insert(1, tau)
    if local:
        dep = dict(type="path", dir="upstream", copy=False)
        requirement = 'path = "upstream"'
    else:
        url = "https://github.com/AxiomMath/CFSG.git"
        dep = dict(type="git", url=url, rev=CFSG, inputRev=CFSG, subDir=None)
        requirement = f'git = "{url}"\nrev = "{CFSG}"'
    packages.insert(0, dict(spec, name="cfsg", inherited=False, **dep))
    config = ('name = "Isomorphism"\nversion = "0.1.0"\nallowNonModules = true\n'
              'defaultTargets = ["Isomorphism"]\n\n[[require]]\nname = "cfsg"\n' + requirement)
    for library in LIBRARIES:
        config += f'\n\n[[lean_lib]]\nname = "{library}"'
    config += """

[[lean_lib]]
name = "GraphIso"
srcDir = "External/graph-iso-lean"
[lean_lib.leanOptions]
autoImplicit = false

[[lean_lib]]
name = "CFSGIntegration"
globs = ["CFSGIntegration.+"]
"""
    return config, json.dumps(manifest, indent=2) + "\n"


def stage(out, upstream):
    require(not out.is_relative_to(ROOT) and not (upstream and out.is_relative_to(upstream)),
            "Choose a new destination outside the source trees")
    config, lock = project_files(upstream is not None)
    out.mkdir(parents=True, exist_ok=False)

    def copy(path):
        dest = out / path.relative_to(ROOT)
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, dest)

    for lib in LIBRARIES:
        copy(ROOT / (lib + ".lean"))
        for src in (ROOT / lib).rglob("*.lean"):
            copy(src)
    graph = ROOT / "External/graph-iso-lean"
    for src in graph.rglob("*.lean"):
        copy(src)
    copy(graph / "LICENSE")
    copy(ROOT / "lean-toolchain")
    (out / "CFSGIntegration").mkdir()
    shutil.copyfile(ROOT / "External/cfsg/LICENSE", out / "CFSGIntegration/LICENSE")
    for name in ("Main.lean", "Smoke.lean", "Signature.lean"):
        shutil.copyfile(HERE / name, out / "CFSGIntegration" / name)
    if upstream:
        # Link only the huge source directories. Lake owns a fresh package root and build tree.
        native = out / "upstream"
        native.mkdir()
        for name in ("CFSG", "Certificates", "Comparator"):
            require((upstream / name).is_dir(), f"Missing source directory {name}")
            (native / name).symlink_to(os.path.relpath(upstream / name, native), target_is_directory=True)
        for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain", "LICENSE",
                     "CFSG.lean", "CFSGWithCertificates.lean", "Certificates.lean"):
            shutil.copyfile(upstream / name, native / name)
    (out / "lakefile.toml").write_text(config)
    (out / "lake-manifest.json").write_text(lock)
    print(f"Prepared {out}. No dependencies fetched or Lean builds run.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path, nargs="?", help="new directory outside the project")
    parser.add_argument("--upstream", type=Path, help="compare and use an existing pinned CFSG tree")
    args = parser.parse_args()
    smoke = (HERE / "Smoke.lean").read_text()
    check_entries(smoke)
    print("Matched the three application statements and argument lists.", flush=True)
    try:
        native = args.upstream.resolve(strict=True) if args.upstream else None
        if native:
            compare(native, smoke)
        if args.destination:
            stage(args.destination.resolve(), native)
    except (OSError, subprocess.CalledProcessError) as error:
        raise SystemExit(str(error))
