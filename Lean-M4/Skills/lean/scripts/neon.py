"""One bounded Gemini request. Nothing here reads a Lean file or a user credential."""
from pathlib import Path
import json
import re
import shutil
import tempfile

from limits import run

MODEL = "gemini-4-neon-medium"
OPTIONS = {
    "toolPermission": "strict", "allowNonWorkspaceAccess": False, "useG1Credits": False,
    "permissions": {"deny": [
        "command(*)", "read_file(*)", "read_file(/)", "write_file(*)", "write_file(/)",
        "read_url(*)", "execute_url(*)", "mcp(*)", "mcp(*/*)"
    ]}
}
RULES = """You are a Lean 4 tactic generator. Use only the mathematical context below.
Do not access files, tools, shell commands, agents, or external sources.
Return only the requested JSON object. Each value must be the complete tactic
body AFTER := by, without an outer by, code fences, comments, explanations or
top-level commands. Use short constructive proofs. Do not use placeholders,
new axioms, native evaluation, macros, option changes or search suggestions.
If stuck return the empty string for that key. Respect the listed Lean version,
imports and signatures. Use earlier lemmas only in declaration order.
Only solve the requested keys. Other statements can serve as context."""
CATEGORIES = [
    ("unknown identifier|unknown constant|unknown namespace|invalid field", "unknown name"),
    ("unknown tactic|unexpected token|unexpected identifier|expected token", "syntax or missing tactic"),
    ("type mismatch|application type mismatch|function expected", "type mismatch"),
    ("failed to synthesize|typeclass", "instance synthesis failed"),
    ("timeout|heartbeat", "too expensive"),
    ("unsolved goals|unsolved goal", "goals remain"),
    ("no goals to be solved", "extraneous tactic"),
    ("did not find|pattern was not found|rewrite", "rewrite mismatch"),
    ("unapproved dependencies", "earlier proof missing or invalid proof dependency"),
    ("unsupported tactic|empty, non-text", "return a plain, nonempty tactic script"),
]


def category(msg):
    return next((label for pat, label in CATEGORIES if re.search(pat, msg, re.I)),
                "proof did not check, try a different approach")


class Failure(Exception):
    def __init__(self, reason, permanent=False):
        super().__init__(reason)
        self.permanent = permanent


def decode(res, keys, stats):
    try:
        events = [json.loads(line) for line in res.out.splitlines() if line.strip()]
        if not all(isinstance(e, dict) for e in events):
            raise ValueError("event")
    except (ValueError, UnicodeError):
        events = []
    results = [e.get("result") for e in events if e.get("event") == "result"]
    result = results[0] if len(results) == 1 and isinstance(results[0], dict) else {}
    err = str(result.get("error", "")) + " " + res.err.decode(errors="replace")
    if res.code or result.get("status") != "SUCCESS":
        if re.search(r"quota|resource.exhausted|rate.limit|unauth|login|sign.in|billing|credit|"
                     r"not recognized|permission denied|unknown (flag|option)|invalid model|"
                     r"forbidden|access denied|not available|not signed|authentication|"
                     r"not provisioned|flag provided but not defined", err, re.I):
            raise Failure("Neon unavailable, access denied, or quota exhausted", True)
        reason = "Neon timed out" if res.code == 124 else "agy failed or returned no valid result"
        raise Failure(reason)
    starts = [e.get("init") for e in events if e.get("event") == "init"]
    if (len(starts) != 1 or not isinstance(starts[0], dict) or
            starts[0].get("model") != MODEL or starts[0].get("permission_mode") != "strict"):
        raise Failure("Unexpected model or permissions", True)
    for e in events:
        if e.get("event") == "step_update":
            step = e.get("step_update")
            if not isinstance(step, dict) or step.get("step_type") not in {
                    "user_input", "agent_response", "finish"}:
                raise Failure("Unexpected external agent step", True)
        elif e.get("event") not in ("init", "result"):
            raise Failure("Unexpected agy event", True)
    stats["model"] = MODEL
    usage = result.get("usage")
    if isinstance(usage, dict):
        stats["usage"] = {k: usage[k] for k in ("input_tokens", "output_tokens",
                          "thinking_tokens", "total_tokens") if isinstance(usage.get(k), int)}
    data = result.get("structured_output")
    if not isinstance(data, dict) or set(data) != set(keys):
        raise Failure("Missing or unexpected proof keys")
    return data


def ask(root, brief, keys, feedback, timeout, history):
    exe = shutil.which("agy")
    if not exe:
        raise Failure("agy not installed", True)
    schema = {"type": "object", "additionalProperties": False, "required": keys,
              "properties": {name: {"type": "string"} for name in keys}}
    prompt = RULES + "\nRequested keys: " + json.dumps(keys) + "\n" + brief
    if feedback:
        prompt += "\nCorrection request. Prior suggestions and diagnostic classes:\n" + json.dumps(
            feedback, ensure_ascii=False)
    data = json.dumps({"event": "user", "message": {"content": prompt}}) + "\n"
    cmd = [exe, "--no-server", "--disable-slash-commands", "--sandbox", "--settings",
           json.dumps(OPTIONS), "--model", MODEL, "--input-format", "stream-json",
           "--output-format", "stream-json", "--print-timeout", f"{timeout}s",
           "--json-schema", json.dumps(schema)]
    with tempfile.TemporaryDirectory(prefix="lean-neon-") as tmp:
        res = run(root, Path(tmp), cmd, cap=2, seconds=timeout + 8, stdin=data.encode())
    stats = {"step": "agy", "requested": keys, "code": res.code, "seconds": res.seconds,
             "cap_gib": 2, "peak_mib": res.peak_mib}
    history.append(stats)
    try:
        return decode(res, keys, stats)
    except Failure as exc:
        stats["reason"] = str(exc)
        raise
