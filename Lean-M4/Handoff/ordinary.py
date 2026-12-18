#!/usr/bin/env python3
"""Reconstruct the ordinary experiment in a fresh directory, without editing the snapshot."""
import argparse
import csv
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys

handoff = Path(__file__).resolve().parent
root = handoff.parent


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest() if file.is_file() else "-"


def check(tree, entries, column):
    for row in entries:
        rel = Path(row["path"])
        if rel.is_absolute() or ".." in rel.parts or rel.suffix != ".lean":
            sys.exit(f"Unexpected patch path {rel}")
        if digest(tree / rel) != row[column]:
            sys.exit(f"Mismatch in {rel} ({column}). Use the original checkpoint.")


def ignored(src, files):
    skip = {".lake", ".git", "logs", "__pycache__"}
    if Path(src) == root:
        skip.update({"Handoff", "Checkpoint.lean", "dependencies.html", "README.md", "RESUME-M4.md"})
    return skip.intersection(files)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path, help="A new directory outside Lean-M4")
    dest = parser.parse_args().destination.expanduser().resolve()
    if dest.is_relative_to(root) or dest.exists():
        sys.exit("Use a fresh destination outside the source tree.")
    if not shutil.which("git"):
        sys.exit("Git is required to apply the patch.")
    with (handoff / "ordinary-files.tsv").open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    check(root, rows, "before_sha256")
    shutil.copytree(root, dest, ignore=ignored)
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    env["GIT_CEILING_DIRECTORIES"] = str(dest.parent)
    cmd = ["git", "apply", "-p1", "--whitespace=nowarn"]
    patch = str(handoff / "ordinary.patch")
    subprocess.run([*cmd, "--check", patch], cwd=dest, env=env, check=True)
    subprocess.run([*cmd, patch], cwd=dest, env=env, check=True)
    check(dest, rows, "after_sha256")
    shutil.copyfile(handoff / "PolicyAudit.lean.in", dest / "PolicyAudit.lean")
    (dest / "README.md").write_text(
        "# Ordinary traversal experiment\n\nThis tree contains a verified copy of the patch bytes. "
        "Some proofs and downstream builds are still open. Follow the ordinary experiment section "
        "in RESUME-M4.md in the source checkpoint.\n")
    print(f"Reconstructed {len(rows)} Lean files in {dest}. No build has run.")


if __name__ == "__main__":
    main()
