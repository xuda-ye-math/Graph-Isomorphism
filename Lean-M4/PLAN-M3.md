# Bounded-degree graph isomorphism at the enumeration bound

## Theorem and scope

Assume exactly `GI.CFSG`, the public classification statement in
`GITheory/FPT/Classification.lean`. Derive a single deterministic bit-RAM
program and two natural constants a and b before quantifying over any
input, order n, or degree bound d. The price is

```text
2 ^ (a * (d * Nat.clog 2 (d + 2))) * (n + 2) ^ b.
```

The encoded-input statement must return `GI.Answers` for every presentation
with both degrees at most d. Its companion must run the actual interpreter
on the two ordered row lists with d measured from their lengths. They share
the program and constants. Charge input, execution and output, cover empty
and edgeless graphs, and output a checkable permutation on success or the
negative answer on failure. The program receives no advice, degree, group
oracle, classification witness or new instruction. Full automorphism group
recovery is separate from this decision-and-witness interface.

## Proof plan

Read the private Pseudo-Proofs in dependency order, ending at 12·1. Keep
the physical encodings, program semantics and existing classification
predicate. Reuse the already checked implementations where their actual
cost can be bounded more tightly. An implementation carrying only a
quartic upper bound cannot be promoted by monotonicity.

| Work | Source and output | Check to pass |
| --- | --- | --- |
| A. State the price and theorem | 1·1–1·2, 12·1. GIModel.Enumeration and Isomorphism.Enumeration | Normalize a constant into the order exponent, prove the row equivalence and simultaneous interpreter result. |
| B. Bound the work tree | 2·3, 8–11. GITheory.Bound.Enumeration and GIReduce.Bound.Enumeration | Identify the actual candidate sizes, branching, contraction and number of requests. Separate polynomial size from the degree-dependent price. |
| C. Pay for each short action | 2·3 and 11. GIReduce.Bound.Enumeration.Window | Bound each invoked action on its actual domain with the necessary kernel and lift. Establish the deterministic cost of the actual implementation. |
| D. Pay for local actions and tables | 4–7, especially 7·5. Local and vector modules | Use the specific simple images or relevant sections. Charge every enumerator, mixed kernel and table operation without a general quartic allowance. |
| E. Install and compose | 11–12. Isomorphism.Enumeration | Construct every routine at its new price, including transport and sorting. Give an explicit path from CFSG to the graph controller with no service hypotheses. |
| F. Audit the endpoint | Verification, README and dependencies.html | Check the actual theorem type, axioms, quantifier order, semantic cost, uniformity and import closure. Refresh the current proof graph and keep a replayable log. |

The initial split is a work schedule. Change a component when its concrete
dependencies require a different argument. In particular, separate a
geometric fourth power in the work-tree recurrence from a fourth power
of d in a cost estimate. Record the replacement and the checked dependency
when each issue closes.

## Acceptance and replay

Use the pinned Lean toolchain and existing package cache. Build touched
modules through `Verification/guard` with warnings treated as errors. Allow
at most four compilation workers with a 12 GiB hard cap per worker and
reserve host headroom. Check intermediate interfaces independently. Use
the cached build for replay. Before announcing completion, check the
joint theorem applied solely to `GI.CFSG`, verify its transitive axioms
against the standard Lean set, and inspect the bit-RAM endpoint. A checked
conditional adapter with a remaining algorithmic premise is an intermediate
result. Only the classification premise may remain at the endpoint.

## From the plan to the installed declarations

The proof is organized around one invariant. A budget on a reference
list pays for an execution only after the program has been shown to
compute the required list, in the required order, within that budget.
For example, counting distinct representatives alone would omit visits
made before duplicate removal. The nonprincipal proof bounds both.

| Part | Where to inspect the construction | Independent check |
| --- | --- | --- |
| A | [Uniform statement](GIModel/Enumeration.lean), [integer normalization](Isomorphism/Enumeration/Budget.lean) and [degree coefficient](GIModel/EnumerationFactor.lean) | [Quantifiers, zero-degree case and budget](Verification/EnumerationBudgetAudit.lean) |
| B | [Contraction and total charge](GITheory/Bound/Enumeration/Tree.lean) | [Tree recurrence](Verification/EnumerationTreeAudit.lean) |
| C | [Short-action program](GIMachine/Window/Enumeration/Price.lean) and [scale comparison](GITheory/Bound/Enumeration/Scale.lean) | [Charged implementations](Verification/CFSGCostAudit.lean) |
| D | [Representative visits](GIReduce/Vector/Homogeneous/Enumeration/NonprincipalDirect.lean), [independent matrix lifts](Isomorphism/Enumeration/Chief/Columns/Solution.lean) and [mixed comparison](Isomorphism/First/Quartic/Ordinary/Elementary/External/Terminal/Order/Enumeration/Branch.lean) | [Order and visit bound](Verification/EnumerationNonprincipalAudit.lean), [matrix agreement](Verification/QuarticProjectedLiftsAudit.lean) and [identity of the installed routines](Verification/CFSGTableIdentityAudit.lean) |
| E | [Installation](Isomorphism/Enumeration/Install.lean) and [joint result](Isomorphism/Enumeration/OfCFSG.lean) | [Literal answer, time charge and proof dependencies](Verification/EnumerationOfCFSGAudit.lean) |
| F | [Classification](GITheory/FPT/Classification.lean), [program semantics](GIModel/Program.lean) and [interpreter](Isomorphism/Enumeration/Evaluator.lean) | [Shared program and exponents](Verification/EnumerationJointCatalogueAudit.lean), [interface register](Verification/Inventory.lean) and [project axioms](Verification/AxiomAudit.lean) |

The two last ingredients for a fixed reply are the
[ordered reduction](Isomorphism/First/Quartic/Ordinary/Elementary/External/Terminal/Order/Enumeration/Bridge.lean)
and the mixed comparison. Their [composition](Isomorphism/First/Quartic/Ordinary/Elementary/External/Terminal/Order/Enumeration/Complete.lean)
has no free algorithm parameter. This is where the temporary
`BranchVisible` premise is discharged. The [weaker cost bounds](Isomorphism/Enumeration/Consequences.lean)
are consequences of the enumeration estimate.

For a replay, follow the [verification instructions](README.md#verification).
The [joint audit](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/ee5674bfb57789d2c685913e68c8d7c0600ab7cf/Lean-M3/Logs/M3-Check.log)
checks that one program and both exponents serve the two input
specifications. The [literal audit](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/ee5674bfb57789d2c685913e68c8d7c0600ab7cf/Lean-M3/Logs/M3-Check.log)
also checks the actual proof dependencies. The [build](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/ee5674bfb57789d2c685913e68c8d7c0600ab7cf/Lean-M3/Logs/M3-Build.log),
[frozen inputs](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/ee5674bfb57789d2c685913e68c8d7c0600ab7cf/Lean-M3/Logs/M3-Inputs.sha256) and [per-file results](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/ee5674bfb57789d2c685913e68c8d7c0600ab7cf/Lean-M3/Logs/M3-Audits.tsv)
refer to the same verification run. The separate native catalogue test
checks compatibility only. Discharging the classification hypothesis
requires an external classification proof.
