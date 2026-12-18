"""Replay tactic bodies in trusted Lean declarations using only installed libraries."""
from dataclasses import dataclass
from pathlib import Path
import json
import os
import re
import shutil
import tempfile
import unicodedata

from limits import Halt, run

ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
NAME = r"[A-Za-z][A-Za-z0-9_']*"
MARK = re.compile(r"^  -- NEON (" + NAME + r")$")
HEADER = re.compile(r"^(?:@\[[^]\n]+\]\s*)?(?:theorem|lemma)\s+(" + NAME + r")(?=\s|:)")
AUTO = object()
CORE = ("rfl", "assumption", "simp", "omega")
EXTRAS = {"positivity": "Positivity", "norm_num": "NormNum",
          "ring": "Ring", "linarith": "Linarith"}
FORBIDDEN = re.compile(
    r"\b(sorry|sorryAx|admit|axiom|axioms|admitGoal|native_decide|decide_cbv_native|"
    r"unsafe|unsafeCast|partial|IO|System|Lean|extern|elab|elab_rules|initialize|"
    r"run_tac|run_elab|run_cmd|evalTactic|ofReduceBool|ofReduceNat|implemented_by|"
    r"macro|macro_rules|syntax|command|set_option|set_heartbeats|declare_syntax_cat|"
    r"open|end|namespace|section|import|prelude|attribute|notation|infix|prefix|postfix|"
    r"lemma|theorem|example|inductive|class|instance|structure|def|opaque|abbrev|where)\b"
    r"|[#\x60\"\\]|/-|--|-\x2f|\b(?:exact|apply|try|simp|aesop)\?"
)


def tactic(body):
    if not isinstance(body, str) or not body.strip() or len(body) > 8192:
        raise ValueError("Empty, non-text or oversized tactic")
    if (FORBIDDEN.search(body) or any(c != "\n" and unicodedata.category(c)
                                      in {"Cc", "Cf", "Zl", "Zp"} for c in body)):
        raise ValueError("Unsupported tactic syntax or command")
    return body.strip()


def libraries(root):
    pin = (root / "lean-toolchain").read_text().strip()
    if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_./:+-]*", pin):
        raise Halt("Expected a single pinned Lean toolchain")
    elan = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    chain = (elan / "toolchains" / pin.replace("/", "--").replace(":", "---")).resolve()
    if not (chain / "bin/lean").is_file():
        raise Halt("Pinned Lean is not installed. No download or version change attempted")
    paths = [root / ".lake/build/lib/lean"]
    manifest = root / "lake-manifest.json"
    if manifest.is_file():
        doc = json.loads(manifest.read_text())
        for pkg in doc.get("packages", []):
            if pkg.get("type") == "path":
                base = root / pkg["dir"]
            else:
                base = root / (doc.get("packagesDir") or ".lake/packages") / pkg["name"]
                base = base / (pkg.get("subDir") or "")
            paths.append(base / ".lake/build/lib/lean")
    return chain, list(dict.fromkeys(p.resolve() for p in paths if p.is_dir()))


def lean_cmd(root, source):
    chain, deps = libraries(root)
    if not shutil.which("bwrap"):
        raise Halt("bubblewrap is required for checking external suggestions")
    args = ["bwrap", "--die-with-parent", "--new-session", "--unshare-all", "--clearenv",
            "--ro-bind", "/usr", "/usr", "--symlink", "usr/lib", "/lib",
            "--symlink", "usr/lib", "/lib64", "--dev", "/dev", "--proc", "/proc",
            "--tmpfs", "/tmp", "--ro-bind", str(chain), "/toolchain"]
    dirs = []
    for i, lib in enumerate(deps):
        dirs.append(f"/cache/{i}")
        args.extend(["--ro-bind", str(lib), dirs[-1]])
    return args + ["--setenv", "LEAN_PATH", ":".join(dirs), "--setenv", "HOME", "/tmp",
                   "--setenv", "PATH", "/toolchain/bin", "--setenv", "LEAN_NUM_THREADS", "2",
                   "--setenv", "MALLOC_ARENA_MAX", "2", "--ro-bind", str(source),
                   "/proof/Check.lean", "--chdir", "/proof", "/toolchain/bin/lean",
                   "-j2", "--json", "Check.lean"]


class Template:
    def __init__(self, text):
        self.lines = text.splitlines()
        # Optional tactics must be in scope. Do not broaden the imports of
        # the target to improve the local hit rate.
        imports = set(re.findall(r"^(?:public )?import\s+([A-Za-z0-9_.]+)", text, re.M))
        fast = list(CORE)
        for name, module in EXTRAS.items():
            if imports.intersection({"Mathlib", "Mathlib.Tactic", "Mathlib.Tactic." + module}):
                fast.append(name)
        self.probe = "first " + " ".join(f'| (trace "picked={s}"; {s}; done)' for s in fast)
        self.holes = {}
        pending = None
        for i, line in enumerate(self.lines):
            header = HEADER.match(line)
            if header:
                pending = header[1]
            if "-- NEON" not in line:
                continue
            tag = MARK.fullmatch(line)
            if not tag or not i or pending != tag[1] or not self.lines[i-1].rstrip().endswith(":= by"):
                raise Halt(f"Expected a named theorem followed by a matching marker at line {i+1}")
            if pending in self.holes.values():
                raise Halt("Use distinct short theorem names in each batch")
            self.holes[i] = pending
            pending = None
        self.names = list(self.holes.values())
        if not 1 <= len(self.names) <= 16:
            raise Halt("A batch needs 1 to 16 marked theorem or lemma declarations")
        if re.search(r"\b(sorry|admit|sorryAx|axiom|native_decide|unsafe|run_tac|run_cmd)\b"
                     r"|^\s*#(?:eval|print|check|reduce|synth|guard\w*|lint|run)\b", text, re.M):
            raise Halt("Use a minimal, trusted template without shortcuts or extra commands")

    def render(self, bodies, audit=True):
        lines, spans = [], {}
        for i, line in enumerate(self.lines):
            if i not in self.holes:
                lines.append(line)
                continue
            name = self.holes[i]
            first = len(lines) + 1
            src = 'fail "missing proof"'
            if name in bodies:
                src = self.probe if bodies[name] is AUTO else tactic(bodies[name])
            lines.extend("  " + s for s in src.split("\n"))
            if audit:
                lines.append("#print axioms " + name)
            spans[name] = (first, len(lines))
        return "\n".join(lines) + "\n", spans


@dataclass
class Verdict:
    good: dict
    errors: dict
    complete: bool
    warnings: int
    picks: dict


def interpret(res, spans, probe=False):
    try:
        events = [json.loads(line) for line in res.out.splitlines() if line.strip()]
    except (ValueError, UnicodeError) as exc:
        raise Halt("Could not parse Lean diagnostics") from exc
    if res.code == 124:
        raise Halt("Local Lean check timed out. Inspect the goal and imports in GPT")
    if res.code and not events:
        raise Halt("Lean process failed before reporting diagnostics: " +
                   res.err.decode(errors="replace")[:240])
    good, errors, picks = {}, {}, {}
    warnings = 0
    probe_lints = False
    for item in events:
        line = item.get("pos", {}).get("line")
        msg = item.get("data", "")
        sev = item.get("severity")
        name = next((key for key, (a, b) in spans.items() if line and a <= line <= b), None)
        # The diagnostic probe intentionally has unused branches. Replay the
        # winning single tactic under the original linter settings for release.
        if (probe and name and line == spans[name][0]
                and item.get("kind") in {"linter.unusedTactic", "linter.unreachableTactic"}):
            probe_lints = True
            continue
        if sev == "warning":
            warnings += 1
        # Lean can attach the remaining goals to the opening "by", before
        # the inserted tactic. Keep actual binder/type errors out of retries.
        if name is None and item.get("kind") == "Tactic.unsolvedGoals":
            name = next((key for key, (a, _) in spans.items() if line == a - 1), None)
        if (probe and name and sev == "information" and msg.startswith("picked=")
                and (msg[7:] in CORE or msg[7:] in EXTRAS)):
            picks[name] = msg[7:]
        if sev == "error" or (sev == "warning" and "uses 'sorry'" in msg):
            if name is None:
                raise Halt(f"Template, import or non-goal error at line {line}: {msg[:340]}")
            errors.setdefault(name, msg[:1200])
        if name is None or line != spans[name][1] or sev != "information":
            continue
        m = re.fullmatch(r"'([^']+(?:'[^']*)*)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", msg.strip(), re.S)
        if m and m[1].split(".")[-1] == name:
            axioms = {a.strip() for a in (m[2] or "").split(",") if a.strip()}
            if not axioms <= ALLOWED:
                errors.setdefault(name, "Unapproved dependencies: " + ", ".join(sorted(axioms - ALLOWED)))
            else:
                good[name] = sorted(axioms)
    for name in spans:
        if name not in good:
            errors.setdefault(name, "Missing matching axiom report")
    for name in errors:
        good.pop(name, None)
    if res.code and not errors and not (res.code == 1 and probe_lints):
        raise Halt("Lean returned nonzero status despite complete diagnostics")
    return Verdict(good, errors, res.code == 0 and not errors, warnings, picks)


def check(root, template, bodies, directory, label, cap, history):
    src, spans = template.render(bodies)
    file = directory / (label + ".lean")
    file.write_text(src)
    with tempfile.TemporaryDirectory(prefix="lean-check-") as tmp:
        result = run(root, Path(tmp), lean_cmd(root, file), cap=cap, seconds=120)
    (directory / (label + ".jsonl")).write_bytes(result.out)
    if result.err:
        (directory / (label + ".err")).write_bytes(result.err)
    stats = {"step": label, "code": result.code, "seconds": result.seconds,
             "cap_gib": cap, "peak_mib": result.peak_mib}
    history.append(stats)
    verdict = interpret(result, spans, probe=all(s is AUTO for s in bodies.values()))
    stats.update(checked=list(verdict.good), warnings=verdict.warnings)
    return verdict
