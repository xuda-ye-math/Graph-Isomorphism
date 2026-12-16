# Independent review of the conditional M2 specification

Reviewed 16 December 2026 during the Lean 4.36.0 port. The [file inventory](Machine.sha256) records 71 inputs to this review, with paths relative to the Lean directory. This was a source review. The operator is responsible for the clean library build, live audit results and regression run.

**Finding.** I found no blocker in the mathematical statement or the charged machine model. The result under review is `GI.quartic_joint_of_cfsg` in `Isomorphism/Quartic/OfCFSG.lean`, line 109. Its mathematical input is one proof of the explicit local classification statement. The result is an existence theorem for a finite program and two absolute natural exponents. It supplies neither numerical exponents nor an extracted executable.

## Classification scope

The definition in `GITheory/FPT/Classification.lean`, line 20, quantifies over every finite simple group carried by a type in universe zero. At least one of the following nine alternatives must hold. They may overlap. The identity check in `Verification/CFSGAudit.lean`, line 19, expands the alternatives up to definitions of the concrete groups and maps.

| Alternative | Required witness |
| --- | --- |
| Cyclic | A prime and an isomorphism to the multiplicative wrapper of its additive residue group. |
| Alternating | An alternating group on at least five letters. |
| Classical | A projective special linear, symplectic, unitary or orthogonal model over a finite field. The orthogonal case uses a quadratic form with trivial radical, dimension at least three and the central quotient of the derived isometry group. |
| Suzuki | A finite field with an automorphism whose square acts by squaring, and an isomorphism from the generated matrix group. |
| Small Ree | A field of size $3^{2m+1}$ and the specified matrix group with the $m$-fold Frobenius. |
| Large Ree | A field of size $2^{2m+1}$ and the Wilson group with the $(m+1)$-fold Frobenius. The source subgroup lies between its commutator and the full group. This permits the derived case at field size two. |
| Split exceptional | A reduced root pairing with Cartan type $G_2,F_4,E_6,E_7$ or $E_8$ and a central surjection from the Geck construction. |
| Diagram exceptional | The $D_4$ case with extension multiplier three or the $E_6$ case with multiplier two, a diagram and an intermediate subgroup containing the derived subgroup of the specified fixed group. |
| Sporadic | An isomorphism to one of 26 fixed Tau Ceti presentations. |

The large Ree and diagram clauses also require a surjection with central kernel. For a nonabelian simple target the kernel must equal the full center, as checked in `GITheory/FPT/Central.lean`. Coverage places no requirement of uniqueness or separate assertion of finiteness and simplicity for every listed presentation. Establishing coverage for these particular models remains an explicit mathematical obligation.

**The premise contains no group-order escape clause.** The local deduction in `GITheory/FPT/Factors.lean` passes to perfect simple factors. A cyclic simple group cannot be perfect. The alternating groups on five and six letters enter an internal small-order case through the bound 360 in `GITheory/Group/Classification/Bridge/Small/Elementary.lean`. For sporadic witnesses the proof can bound the order by a fixed maximum over 26 cardinalities. An infinite presentation has natural cardinality zero and cannot be isomorphic to the finite target. That maximum is a proof constant. The program receives no classification certificate, cardinality table or recognition oracle.

The alternative route in `GITheory/FPT/Blueprint.lean`, line 29, assumes catalogue exhaustion, 26 native-to-presentation comparisons and solvability of the outer quotient for nonabelian catalogue simple groups. It derives the same `GI.CFSG.Factors` via a different treatment of the Ree and Tits cases. Neither implication here establishes that the two assumption sets imply one another. A source import walk found 8,733 project and vendored modules under `Isomorphism.Quartic.OfCFSG`, including 299 GraphIso and 38 Tau Ceti modules. No module under `CFSG`, `Verification` or `Integration`, and no `GITheory.FPT.Blueprint`, appeared. The catalogue path added 59 modules, including 11 compact CFSG modules. Counts exclude Lean, Mathlib and other package dependencies. A signature comparison or smoke test leaves the three provider proofs outstanding.

## Uniformity, answers and charges

1. The classification proof precedes the shared existential triple $p,a,b$. Both universal statements are under that triple. The program and the exponents therefore cannot depend on $n,d$, graph labels, presentation order or a particular input. `QuarticEvaluator.pointwise_iff` is applied before leaving those three binders.
2. The first clause covers every pair of simple undirected graphs on `Fin n`, every common degree bound and every valid encoded pair. Existence of such words is proved by `exists_encoding` in `GIModel/Encoding.lean`. Neighbor lists are duplicate-free with exactly the adjacent vertices, in arbitrary order. `actualDegree_le_iff` identifies the maximum of the two row-length maxima with the least common bound. This permits empty or disconnected graphs and gives zero for the empty pair. Invalid words lie outside the promise.
3. The second clause starts the interpreter on the graph word alone, in register zero with empty auxiliary registers and zero memory. The unary word carries the order and rows with one-based vertex labels. The degree and fuel are unavailable to the program. For the empty pair the input has three false delimiters and the positive output has the tag true followed by one false delimiter. The normalization absorbs the absolute coefficient $C$ into $b+\lceil\log_2 C\rceil$ using $n+2\ge2$, including this boundary case.
4. In `GIModel/Program.lean` the syntax contains finite control, push, pop, one-bit loads and one-bit stores. Addressed access costs the address length plus two. Every transition has positive cost. A successful call to `RAM.run` gives a terminating execution with exact transition charge $c$ by `GIMachine/Execution.lean`. Conversely, fuel at least that charge suffices. The sum of input length, $c$ and register-one length must fit $2^{a d^4}(n+2)^b$. The unbounded state functions are initialized explicitly. The finite journal and control audits describe a finite history and a fixed control table for such runs. Their storage estimates do not assert the same time on a tape machine.
5. Register one must hold either exactly the single false bit together with impossibility of every adjacency-preserving permutation, or true followed by a permutation table mapping the first graph to the second in both adjacency directions. `Answers` also requires successful decoding. These conditions force a correct decision and a valid witness in every positive case.

Use `GIModel/Quartic.lean` for the internal quartic budget with coefficient and `Isomorphism/Quartic/OfCFSG.lean` for the normalized result. The legacy `GI.UniformGI` declaration in `GIModel/MainStatements.lean` retains a different budget from `GIModel/Cost.lean`. Its presence in the file that defines `Answers` supplies no stronger result.

## Verification boundary

The active suite includes the expanded classification, literal graph and interpreter clauses, the shared-witness checks on both routes, finite data and control, and the project axiom inventory. `Verification/Inventory.lean` checks the single explicit argument and the exact conjunction under three common binders. It inspects opaque bodies and recursor rules as well as types. The axiom allowlist is `propext`, `Classical.choice` and `Quot.sound`. Explicit theorem inputs require separate checks because they are absent from an axiom report.

The guard imposes a per-job systemd memory limit, disallows swap, checks available memory against a 12 GiB reserve and monitors private usage. Reservations share a lock directory per build root. Using one guard root for all simultaneous builds preserves the shared accounting. The build record hashes sources and records object size and modification time. Those records support freshness checks in a trusted workspace. Source digests and a clean build are needed when the previous cache is untrusted. The stock Lean kernel, toolchain and package inputs remain part of the computational trust boundary.

The accompanying [controls.py](../controls.py) uses a literal specification independent of the declaration source. Its positive control assigns the existing theorem to that type. Each of 14 separate changes must produce exactly one type mismatch at the production theorem. This tests statement fidelity. Rejection alone says nothing about whether a changed assertion admits some other proof.

I checked that moving six more audits to the serial group and raising the worker limit to `-M 6000` preserved all 470 distinct audits (10 serial and 460 in the two-worker queue), and verified the operator’s log showing acceptance of the literal statement and rejection of all 14 changes with `controls.py` at `-M 8600`.
