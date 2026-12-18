---
name: lean
description: Formalize or repair Lean 4 proofs and Mathlib developments. Have GPT design interfaces and review results, use local Lean checks, and delegate scoped tactic bodies through agy to Gemini 4 Neon with bounded retries and GPT fallback. Use for Lean programming and proof audits, including Graph Isomorphism M4.
---

# Lean 4

GPT owns the mathematical argument, statement, imports, project edits, costs, dependency structure, and final verification. Neon can supply tactic bodies for well-specified leaves. Respect the current scope of work. A test, review, or question does not reopen a paused milestone.

## Choose the next obligation

1. Read project instructions and the pinned toolchain. Check existing definitions, nearby proofs and the intended hypotheses. For M4, consult [RESUME-M4.md](../../RESUME-M4.md), [PLAN-M4.md](../../PLAN-M4.md), and the bundled [proof outline](../../Pseudo-Proofs/README.md) as needed. Keep `GI.CFSG` visible and preserve the same program, witness, accounting and quantifiers in both interfaces.
2. Reproduce a failure with the smallest faithful imports. Search local sources first, including `.lake/packages/mathlib/Mathlib`. Confirm candidate signatures with `#check` or an available Lean language server. Inspect the actual goal after unfolding only the relevant definition. Use `exact?`, `apply?` or `simp?` selectively and keep concrete proofs. Diagnose elaboration and definitional equality before increasing budgets.
3. Keep new algorithms, missing hypotheses, nontrivial decomposition, difficult dependent casts, and interface or trust decisions with GPT. Batch related small claims with explicit variables, typeclass assumptions, known helper signatures and declaration order. Prefer 3 to 10 per batch. Keep unrelated or independent goals separate when an early failure would block the rest.

## Delegate and verify

Read [the runner instructions](references/runner.md) before using `scripts/lean.py`. Use offline mode by default. Use `prove` only with permission to share the task and an approved agy account. Use `local` and GPT directly when remote delegation is excluded or there is no suitable shareable brief. An unrelated project's private material needs its own authorization. Do not send a repository, entire draft, credentials, private paths, or raw local logs. Use English in Lean files.

- Prepare a trusted scratch template and a separate short, shareable text brief. Keep the statement fixed. Only the designated tactic positions can vary. The runner tries cheap local tactics before requesting structured responses from `gemini-4-neon-medium`. No MCP daemon is needed.
- One attempt and one correction are the limit for a goal. A failed call, invalid output, or rejected proof counts. Keep accepted leaves. If the service fails twice consecutively, continue the rest of the job in GPT. Do not silently switch provider, model, account, or billing.
- On exit 2, **the current GPT takes over now**. Read the unresolved diagnostics locally, fill the missing proofs using your own reasoning, and run offline `verify`. Do not ask the user to finish proofs or initiate another Neon batch for the same failed goals. For a failed GPT proof, inspect the first real error, reduce or split the goal, and continue locally.
- On exit 3 diagnose the setup or resource problem. Stop heavy work if memory is tight. Keep limits in force when fixing an issue. On cancellation stop. Never auto-resume a user pause.

## Acceptance

Check the exact original types and the bodies before transferring just the verified proof edits. Recheck the original module with its real imports and the affected dependents under the project's memory guard. A scratch success covers only its stated goals. It cannot certify a larger theorem or milestone. For M4 keep the working copy separate from the archived milestones and use `Verification/guard` for project checks. Use the existing project audits for milestone claims.

Reject admitted proofs, weakened statements, added assumptions, unchecked evaluation, or dependencies beyond `propext`, `Classical.choice`, and `Quot.sound`. Verify axiom dependencies in Lean, including transitively through helpers. Report what actually passed, unresolved issues, and any extra assumptions. Keep long compiler traces in local evidence files.

Workflow references include [lean4-skills](https://github.com/cameronfreer/lean4-skills), [Writing Lean Proofs](https://github.com/trailofbits/skills/tree/main/plugins/writing-lean-proofs) and [the Lean axioms reference](https://lean-lang.org/doc/reference/latest/Axioms/). The bundled runner expects the Linux facilities listed in its instructions. Lean can build the project without this runner.
