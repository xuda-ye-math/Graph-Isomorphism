# Local proof runner

Run the examples from the Lean-M4 directory. The script locates this project relative to its own file. Keep the bundled skill under Skills/lean, even when linking it from a local skill collection. It uses Python 3.11+, systemd user services, cgroup v2, bubblewrap, an installed Elan toolchain, and existing Lake caches on Linux. No package installation or full build is performed. Only `prove` can contact Gemini. `doctor` checks the local compiler and reports the CLI path without testing remote availability.

```bash
root="$(pwd -P)"
runner="$root/Skills/lean/scripts/lean.py"
job=$(mktemp -d)
"$runner" doctor --root "$root"
```

Use a fresh output directory on each invocation. With no `--out`, the script creates one under the system temporary directory and prints its path. Store evidence elsewhere only when needed.

## Prepare a batch

In a trusted local `$job/goals.lean`, put a marker on its own line immediately after `:= by`. Indent it by two spaces. Each key must be the actual, distinct, simple ASCII name of a top-level `theorem` or `lemma` within its namespace. Use up to 16 goals. Use small scratch aliases if needed. Import only prerequisites available in the cache. Avoid importing the very theorem being tested. The template is for staging, without metacommands or placeholders.

```lean
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite

namespace Trial
open Module

theorem estimate (a b : ℕ) (h : 3 * a ≤ 2 * b) : 4 * a ≤ 3 * b := by
  -- NEON estimate

variable {F K V : Type*} [Field F] [Field K] [Algebra F K]
  [AddCommGroup V] [Module F V] [Module K V] [IsScalarTower F K V]
theorem tower : finrank F K * finrank K V = finrank F V := by
  -- NEON tower

end Trial
```

For delegation write `$job/brief.txt` by hand. This text and the requested keys are sent to Gemini. Give only the needed public or approved facts. List every key in the brief. Use the same names as the template and never include the desired answer. The runner cannot assess confidentiality for you. A short brief for the example follows.

```text
Lean 4.36 with mathlib, finite dimensions and scalar towers.
open Module
theorem estimate (a b : ℕ) (h : 3 * a ≤ 2 * b) : 4 * a ≤ 3 * b
variable {F K V : Type*} [Field F] [Field K] [Algebra F K]
  [AddCommGroup V] [Module F V] [Module K V] [IsScalarTower F K V]
theorem tower : finrank F K * finrank K V = finrank F V
```

```bash
"$runner" prove --root "$root" --template "$job/goals.lean" \
  --brief "$job/brief.txt" --out "$job/result"
```

For offline work use `local` instead of `prove` and omit `--brief`. The initial pass tries reflexivity, assumptions, simplification and linear natural/integer arithmetic. It also tries `positivity`, `norm_num`, `ring` and `linarith` when their Mathlib imports are explicit. A request groups remaining keys in one fresh CLI process. A single repair request can reuse the same brief with prior suggestions and coarse diagnostic categories. Full compiler messages stay local. [Antigravity headless mode](https://antigravity.google/docs/cli/headless/) supplies the structured output, model and usage checks. The process has an empty working directory, strict permissions, no shared server and no automatic credit overage opt-in. Normal provider account and retention policies apply.

## Read the result

| Exit | State | Action for GPT |
|---|---|---|
| 0 | ready or verified | Review `verified.lean` against the trusted source after a proof run. Inspect `audit.lean`, `audit.jsonl` and `report.json` for evidence. |
| 2 | needs_gpt | Inspect `diagnostics`, `unresolved`, and `answers.json`. Preserve solved entries. Complete empty entries locally. |
| 3 | paused | Read the reason. Fix missing dependencies or template errors locally. For a memory refusal, release capacity before any further checks. |
| 130 | cancelled | No automatic retries. |

On handoff, copy `answers.json` to `$job/gpt.json` and fill empty values with complete tactic strings after `by`. The keys must match exactly. Use no commands, comments, quotations or metaprogramming. For example, `{"estimate":"omega","tower":"exact finrank_mul_finrank F K V"}`. Use this offline command even when an earlier service call failed.

```bash
"$runner" verify --root "$root" --template "$job/result/template.lean" \
  --answers "$job/gpt.json" --out "$job/gpt-check"
```

If an otherwise valid proof needs syntax outside the runner's restricted subset, GPT can check it manually in a trusted private scratch module under the project guard. Never bypass checks on unreviewed model output. Automatic acceptance requires an error-free Lean run and an axiom report per declaration. A partially successful run is never a verified file.

## Resource policy

Two concurrent runner workers at most, including checks. Each Neon process has a 2 GiB cap. Lean runs with two threads and 8 GiB by default. Set `--gib` to 4, 6, 8 or 12 if warranted. The host reserve is 12 GiB. For the real M4 root each worker also uses the project's existing four-slot guard. Respect its reservations and the user's total of five concurrent subagents across tools. Avoid new workers if another part of the job is already at the limit.

The worker stops under memory pressure. There is no unguarded fallback. Each Lean check has a 120 second timeout. One Neon request has a default 300 second budget, adjustable with `--timeout` between 10 and 600 seconds. Do not run workers as persistent services.
