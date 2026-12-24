# How to check the bit cost

Start with [`GI.Verification.M5.checked`](M5Audit.lean) and the two short definitions [`Literal`](M5Contract.lean) and [`Receipt`](../Isomorphism/LogSquared/Receipt.lean). The existential quantifiers for the program and its exponents precede both statements. One finite program receives the two adjacency tables in any valid row order. Its only initialized register is register zero. The degree used in the bound is the larger of the two maximum row lengths. No bound or clock is passed as data.

| Question | Read |
| --- | --- |
| What is a legal primitive? | [Program](../GIModel/Program.lean). Inspect `Test`, `Op`, `Program` and their semantics. The syntax has no instruction for a mathematical oracle. |
| What exactly gets counted? | [Recount](../Isomorphism/LogSquared/Recount.lean). Read the first four definitions and `replay`. The replay counts each transition, each data bit read or written, and all address bits before each access. It has no call to the original cost function. |
| Can the two counters disagree? | [sameRun](../Isomorphism/LogSquared/Recount.lean#L66) holds for every configuration and fuel, including exhaustion. [recount_iff](../Isomorphism/LogSquared/Recount.lean#L83) keeps the same program and the same exponents. |
| Is the input promise inhabited? | [exists_presentation](../GIModel/Encoding.lean#L20) gives a presentation of every finite simple graph. [wire](../Isomorphism/Enumeration/Evaluator.lean#L18) contains the order and both adjacency tables. |
| What must be returned? | [rawReply](../Isomorphism/LogSquared/Words.lean#L23) requires both generating lists on both branches. The positive branch also gives a witness. The negative branch rules out every permutation. |

The inequality is
$$
|\mathrm{input}| + \mathrm{ticks} + \mathrm{reads} + \mathrm{writes} +
\mathrm{addressBits} + |\mathrm{output}| \le B(n,d).
$$
The memory operation itself is a tick. Its data bit and address contribute the other charges. Branches, sequence dispatches and loop tests contribute ticks, including the last unsuccessful loop test. The replay bound only limits the interpreter. Exhaustion with pending work produces no receipt.

## What to compare

| Check | Evidence |
| --- | --- |
| One finite program and two absolute exponents | [`checked`](M5Audit.lean) produces `p, a, b` once and uses them for `Literal`, `Recounted` and `Receipt`. |
| Same input, bound and final state | [`sameRun`](../Isomorphism/LogSquared/Recount.lean) compares the two interpreters before any graph-specific argument. The actual maximum degree is computed from the two tables. |
| Exact output | [`literal_iff`](M5Contract.lean) exposes both subgroup equalities and the negative answer. [`raw_iff`](../Isomorphism/LogSquared/Words.lean) compares the literal word with the reply codec. |
| Missing data and free work | [Controls](M5Controls.lean) rule out trailing bits, omitting a list, a proper subgroup and an insufficient budget. [Evaluator tests](LogSquaredRecountAudit.lean) include repeated memory accesses, a loop and fuel exhaustion. |
| Resolved subroutines | [`native_programs`](../Integration/LogSquared/Heavy.lean) takes a short-string contract. The [provider](../Integration/LogSquared/StringProvider.lean) discharges it in [`Main`](../Integration/LogSquared/Main.lean). The [proof-term log](../Logs/M5-Replay.log) records selected dependencies. The [path table](../Logs/M5-Paths.log) follows the program proofs through the charged expansion tree and the two output tables. |
| Mathematical premise | [`classification_iff`](M5Contract.lean) identifies the independently stated family list with `GI.CFSG`. Compare this argument in the theorem type with the [Lean axiom reports](../Logs/M5-Axioms.log). |

## Rechecking

From `Lean-M5`, after fetching the pinned Mathlib cache, the following checks the two evaluators in the compact build.

```sh
Verification/guard lake build +Isomorphism.LogSquared.Receipt
Verification/guard lake env lean -j2 -DwarningAsError=true Verification/LogSquaredRecountAudit.lean
```

This tests the evaluators. For the installed M5 program use the [isolated verification root](../README.md#run-lean). [`GI.log_squared_recount_of_cfsg`](../Integration/LogSquared/Main.lean) supplies one program satisfying `FullBound`, the measured statement and both recount formulations under the classification hypothesis.

This verifies the stated bit machine. Its primitive costs, the meaning of the classification hypothesis and the graph and answer formats remain the small human review boundary. No claim about the wall-clock time of Lean, code extraction, or a particular processor follows from the count.
