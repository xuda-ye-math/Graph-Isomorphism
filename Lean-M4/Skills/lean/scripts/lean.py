#!/usr/bin/python3 -I
"""Bounded proof assistance for Codex. Only the prove command may contact agy."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import signal
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from checker import AUTO, Template, check, libraries, tactic
from limits import GI_ROOT, Halt, RESERVE, available
import neon

DOCTOR = "import Init\ntheorem checkLean (n : Nat) : n = n := by\n  -- NEON checkLean\n"
MAX_CALLS = 2


def write_json(path, data):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n")
    tmp.replace(path)


def read_brief(path, source, names):
    if path.samefile(source) or path.suffix == ".lean" or path.stat().st_size > 24576:
        raise Halt("Provide a separate minimal shareable text brief up to 24 KiB")
    text = path.read_text()
    if not text.strip() or any(not re.search(r"(?<!\w)" + re.escape(n) + r"(?!\w)", text)
                               for n in names):
        raise Halt("Include every theorem key in the shareable brief")
    if re.search(r"/(?:home|root|data|tmp|mnt|Users)/|-- NEON|-----BEGIN|"
                 r"(?i:bearer\s+|(?:api[_-]?key|password|secret|auth_token)\s*[:=])", text):
        raise Halt("Remove paths, markers and possible secrets from the shareable brief")
    return text


def solve(args, out, report):
    root = args.root.resolve(strict=True)
    history = report["history"]
    if args.mode == "doctor":
        pin = (root / "lean-toolchain").read_text().strip()
        report.update(pin=pin, libraries=len(libraries(root)[1]), agy=shutil.which("agy"),
                      model=neon.MODEL, host_available_gib=round(available(), 1),
                      host_reserve_gib=RESERVE, project_guard=root == GI_ROOT)
        v = check(root, Template(DOCTOR), {"checkLean": "rfl"}, out, "doctor", args.gib, history)
        if not v.complete:
            raise Halt("Lean sanity check failed")
        return "ready"

    text = args.template.read_text()
    tmpl = Template(text)
    (out / "template.lean").write_text(text)
    report["names"] = tmpl.names
    accepted = {}
    last = {}
    failures = {}
    report["resolved_by"] = origins = {}
    report["diagnostics"] = failures

    def save():
        todo = [n for n in tmpl.names if n not in accepted]
        report["unresolved"] = todo
        write_json(out / "answers.json", {n: accepted.get(n, "") for n in tmpl.names})
        write_json(out / "report.json", report)
        return todo

    def replay(bodies, label, by):
        nonlocal accepted
        v = check(root, tmpl, bodies, out, label, args.gib, history)
        accepted = {n: v.picks[n] if bodies[n] is AUTO else bodies[n]
                    for n in v.good if n in bodies and (bodies[n] is not AUTO or n in v.picks)}
        for n in tmpl.names:
            if n in accepted:
                origins.setdefault(n, by)
                failures.pop(n, None)
            else:
                origins.pop(n, None)
                if n in bodies:
                    failures[n] = v.errors.get(n, "Proof could not be confirmed")
        report["axioms"] = v.good
        pending = save()
        if not pending and not v.complete and label != "local":
            raise Halt("Inconsistent Lean exit status")
        return pending

    save()
    if args.mode == "verify":
        supplied = json.loads(args.answers.read_text())
        if not isinstance(supplied, dict) or set(supplied) != set(tmpl.names):
            raise Halt("An offline check requires an exact key match")
        pending = replay({n: tactic(s) for n, s in supplied.items()}, "offline", "supplied")
    else:
        pending = replay(dict.fromkeys(tmpl.names, AUTO), "local", "Lean")

    if pending and args.mode == "prove":
        brief = read_brief(args.brief, args.template, tmpl.names)
        for attempt in range(1, MAX_CALLS + 1):
            feedback = {}
            if attempt > 1:
                for n in pending:
                    feedback[n] = {"issue": neon.category(failures.get(n, "")),
                                   "previous": last.get(n, "")[:2000]}
            report["calls"] = attempt
            save()
            try:
                response = neon.ask(root, brief, pending, feedback, args.timeout, history)
            except neon.Failure as exc:
                for n in pending:
                    failures[n] = str(exc)
                if exc.permanent:
                    break
                continue
            attempt_bodies = {}
            for name in pending:
                try:
                    attempt_bodies[name] = tactic(response[name])
                except ValueError as exc:
                    failures[name] = str(exc)
            last = attempt_bodies
            write_json(out / f"candidates-{attempt}.json", last)
            if attempt_bodies:
                pending = replay({**accepted, **attempt_bodies}, f"round-{attempt}", "Neon")
            if not pending:
                break

    if not pending:
        pending = replay(accepted, "audit", "supplied")
    if pending:
        save()
        return "needs_gpt"
    (out / "verified.lean").write_text(tmpl.render(accepted, audit=False)[0])
    return "verified"


def parse():
    p = argparse.ArgumentParser(description=__doc__)
    cmds = p.add_subparsers(dest="mode", required=True)
    for mode in ("doctor", "local", "prove", "verify"):
        sub = cmds.add_parser(mode)
        sub.add_argument("--root", type=Path, default=Path.cwd(), help="Directory with lean-toolchain")
        sub.add_argument("--gib", type=int, choices=(4, 6, 8, 12), default=8)
        sub.add_argument("--out", type=Path, help="New private output directory, defaults to /tmp")
        if mode != "doctor":
            sub.add_argument("--template", type=Path, required=True)
        if mode == "prove":
            sub.add_argument("--brief", type=Path, required=True,
                             help="Only this user-approved brief and goal identifiers go to Neon")
            sub.add_argument("--timeout", type=int, default=300, metavar="SECONDS")
        if mode == "verify":
            sub.add_argument("--answers", type=Path, required=True)
    args = p.parse_args()
    if args.mode == "prove" and not 10 <= args.timeout <= 600:
        p.error("Choose 10 to 600 seconds per Neon call")
    return args


def main():
    os.umask(0o077)
    args = parse()
    if args.out:
        out = args.out.absolute()
        try:
            out.mkdir(mode=0o700)
        except OSError as error:
            print(f"Use a new --out directory: {error}", file=sys.stderr)
            return 3
    else:
        out = Path(tempfile.mkdtemp(prefix="lean-proof-"))
    report = {"status": "running", "directory": str(out), "history": [], "calls": 0}
    print(f"Local evidence: {out}", file=sys.stderr, flush=True)
    try:
        report["status"] = solve(args, out, report)
    except (Halt, OSError, ValueError, KeyError, TypeError) as exc:
        report.update(status="paused", reason=str(exc)[:550])
    except KeyboardInterrupt:
        report.update(status="cancelled", reason="Operator stopped this run")
    write_json(out / "report.json", report)
    summary = {k: v for k, v in report.items() if k not in {"diagnostics", "history", "axioms"}}
    if report["status"] == "needs_gpt":
        summary["next"] = "Codex must solve the remaining goals directly and use offline verify."
    print(json.dumps(summary, ensure_ascii=False))
    return {"verified": 0, "ready": 0, "needs_gpt": 2, "cancelled": 130}.get(report["status"], 3)


if __name__ == "__main__":
    def cancel(_sig, _frame):
        raise KeyboardInterrupt
    for sig in (signal.SIGTERM, signal.SIGHUP):
        signal.signal(sig, cancel)
    sys.exit(main())
