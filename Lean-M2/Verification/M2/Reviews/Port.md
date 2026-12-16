# Independent source review of the Lean 4.36 port

**Finding.** I found no weakening of the graph problem, the uniform bound or the charging rule. The principal result is the implication `GI.quartic_joint_of_cfsg` in `Isomorphism/Quartic/OfCFSG.lean`. It proves existence of a finite program under one classification premise. The classification proof, numerical values for the exponents and extraction of an executable remain outside this claim.

## What changed

I compared the five project library roots and their subtrees with the pre-migration Lean 4.37 sources. All 9,004 paths agree. Of these, 154 files differ. All five entry files, every file in `GIModel`, the local classification and factor declarations, the evaluator equivalence, the catalogue theorems and the machine execution and linking rules agree byte for byte. The earlier source already stated the normalized quartic bound. The port adds a direct run theorem and a conjunction sharing its witnesses.

## Attempts to falsify the specification

* **Advice or separate programs.** The joint proof opens one existential triple and applies `pointwise_iff p a b` with precisely those witnesses. Every input quantifier follows the triple. The degree and fuel occur in the analysis. Register zero receives only the row encoding, all remaining registers start empty and memory starts at zero. The code has no function-valued operand. In `GIMachine/Link.lean`, the same finite subroutine replaces every call and the sum charges every occurrence.
* **Missing graphs or ambiguous outputs.** `exists_encoding`, `Presents.length` and `actualDegree_le_iff` cover arbitrary neighbor orders and measure both graphs. The empty pair has input `000`, degree zero and positive answer `10`. On two vertices, an edgeless first graph and a single edge in the second give degree one and force exactly `0`. A positive answer specifies an entire permutation preserving and reflecting adjacency. A negative answer excludes every permutation.
* **Undercharging.** Each step has positive cost. A memory operation costs the address length plus two. The final inequality separately covers both word lengths and all transition costs. The controller's $3n^2$ calls, request bound $409600(n+2)^{12}$ and quartic fee sum match the last chapter of the outline. Raising the internal degree to at least five costs an absolute factor $2^{625a}$. Adding $\lceil\log_2 C\rceil$ to the polynomial exponent absorbs the full leading constant even for $n=d=0$.

## Classification boundary

`GI.CFSG` asks for coverage of finite simple groups by the nine local alternatives in the first chapter. The numerical small-order case is internal. For instance, `SmallBridge.of_alternating` derives it for degrees five and six. The separate catalogue deduction uses coverage, identification of the 26 sporadic presentations and solvability of the indicated outer quotients. Both proofs reach `GI.CFSG.Factors` independently.

I matched the three provider headers, the inner subgroup and the Schreier predicate against the staged upstream sources. All nine file digests in `Integration/CFSG/interfaces.sha256` matched. This was a source review. Compilation, axiom checks and kernel replay are separate evidence.
