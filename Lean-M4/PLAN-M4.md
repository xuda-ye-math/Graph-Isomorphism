# M4 · Bounded-degree graph isomorphism in single-exponential time

Planning baseline, 17 December 2026 · [M3](PLAN-M3.md) · [Bundled M4 outline](Pseudo-Proofs/README.md) · [Public proof of the second bound](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/911cc9fb00a0e3b0c790b4ebf20f1aa631b8bf6b/Pseudo-Proofs/12_graph/1_main.md#12_graph/1_main::thm::linear)

M4 targets the decision and witness part of Theorem 16.14 under the same [classification statement](GITheory/FPT/Classification.lean#L20) as M3. The public proof keeps the coordinate system of Theorem 12.11 and changes how a local subspace comparison is solved. The installed M3 program also enumerates several other groups. Each such use needs an independent cost argument or a different algorithm.

This is a plan. The checked endpoint remains [M3](Isomorphism/Enumeration/OfCFSG.lean#L60). Paths in links refer to existing files. Names in the proposed module column below are new.

## Recommended start

1. Adapt the private rate, cost and graph statements in Section 2. Keep the public proof and archived M3 unchanged.
2. Define the exact graph statement and exercise the one-span interface on a small group. In parallel, test the two structural obstacles, repeated forest normalization and the synchronization of component maps.
3. Develop the natural alternating coordinates and the auxiliary algorithm in separate branches of the proof. Join them only after each has an execution and cost theorem. Section 7 gives the concrete build order.

## 1. Acceptance criterion

Prove `GI.single_exponential_joint_of_cfsg` with the following visible type. Work in `namespace GI` with `open EnumerationEvaluator`. Use the same wire and permutation encodings as the [current evaluator](Isomorphism/Enumeration/Evaluator.lean). The displayed code is a specification of the type.

```lean
theorem single_exponential_joint_of_cfsg (h : GI.CFSG) :
    ∃ (p : RAM.Program) (a b : ℕ),
      (∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        Answers p G H input (2 ^ (a * d) * (n + 2) ^ b)) ∧
      (∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (r s : Fin n → List (Fin n)),
        (∀ i, (r i).Nodup ∧ ∀ j, j ∈ r i ↔ G.Adj i j) →
        (∀ i, (s i).Nodup ∧ ∀ j, j ∈ s i ↔ H.Adj i j) →
        let w := wire r s
        let d := max (Finset.univ.sup fun i => (r i).length)
                     (Finset.univ.sup fun i => (s i).length)
        let limit := 2 ^ (a * d) * (n + 2) ^ b
        ∃ c final, RAM.run limit
            ⟨[p], ⟨fun i => if i = 0 then w else [], fun _ => false⟩⟩ =
            some (c, final) ∧
          w.length + c + (final.reg 1).length ≤ limit ∧
          ((final.reg 1 = [false] ∧ ∀ σ : Equiv.Perm (Fin n),
              ¬ (∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j))) ∨
            ∃ σ : Equiv.Perm (Fin n),
              final.reg 1 = true :: labels (List.ofFn σ) ∧
              ∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j)))
```

The only mathematical input is the covering assertion for finite simple groups. It lists prime cyclic groups, alternating groups of degree at least five, the specified classical and exceptional families and the 26 indexed sporadic presentations. Derive [`GI.CFSG.Factors`](GITheory/FPT/Factors.lean) internally. Any recognition, order, representation, field algorithm or running-time hypothesis used below must be discharged before exporting the theorem. Keep the existing CFSG interface compatible with a future upstream proof.

One program and the same two constants work on both clauses, including empty graphs, edgeless graphs, arbitrary row orderings and loose upper bounds. The program receives only the encoded graph pair. Count input bits, transition charges and all output bits. Full automorphism-group generators and the sharper bound from Part VI are separate goals.

## 2. Adjust the private Pseudo-Proofs first

The private outline already contains [the single-subspace theorem](Pseudo-Proofs/6_auxiliary/18_algorithm.md#6_auxiliary/18_algorithm::lem::span), [the mixed reduction](Pseudo-Proofs/6_auxiliary/19_light.md#6_auxiliary/19_light::prop::mixed) and [the two-rate entry argument](Pseudo-Proofs/7_vectors/5_entries.md#7_vectors/5_entries::prop::entries). Preserve all twelve chapter paths. No new dependency page or notes directory is needed.

The baseline validator checked 77 Markdown proof and reference files and 14,358 KaTeX expressions without errors. Comparing numbered files against the public outline gives 68 identical files out of 76. In particular, all of 6·1–6·18 is present verbatim. These checks establish structure and textual agreement only.

Following explicit item links from `6_auxiliary/18_algorithm::lem::span` adds 90 items in 6·1–6·18 beyond the current private `12_graph/1_main::thm::main`, plus [the orbit corollary](Pseudo-Proofs/4_tables/1_labels.md#4_tables/1_labels::cor::orbit) and the HLM citation. This is a reading list. It counts definitions and supporting statements, and gives no percentage of Lean completion. The ordered-list theorem and its corollary in 6·18 can wait.

| Private files | Planned change | Acceptance test |
| --- | --- | --- |
| [1·1](Pseudo-Proofs/1_model/1_target.md), [1·2](Pseudo-Proofs/1_model/2_machine.md) | Keep $\mathsf E(d)=d\lceil\log(d+2)\rceil$ for the first bound. Let $B^{g}_{a,b}(n,d)=2^{a g(d)}(n+2)^b$ with $g=\mathsf E$ or $g(d)=d$. Factor the measured-degree, word and normalization lemmas over these two choices. | Both old and new rates have value zero in the exponent at $d=0$. Preserve both reply formats. Update the fixed-cutoff argument in 1·1 too. |
| [2·3](Pseudo-Proofs/2_groups/3_services.md) | Specialize `def::sizes` to $(\mathsf F(D),\nu)=(D,3)$ in the paper argument. Separate the short-record and string estimates from the factorial clause of `lem::enumeration_price`. | Any fixed polylogarithmic power needed on a short domain is absorbed. No unrestricted factorial estimate enters the linear exponent. |
| [2·4](Pseudo-Proofs/2_groups/4_mass.md), [6·1](Pseudo-Proofs/6_auxiliary/1_forest.md), [6·3](Pseudo-Proofs/6_auxiliary/3_representations.md), [6·17](Pseudo-Proofs/6_auxiliary/17_recursion.md) | State the weaker sufficient mass and primitive-action estimates locally. Record which properties the recursion actually uses. See Sections 4 and 5. | The new route can keep the existing classification premise without adding a base-size theorem as an assumption. |
| [6·18](Pseudo-Proofs/6_auxiliary/18_algorithm.md), [6·19](Pseudo-Proofs/6_auxiliary/19_light.md) | State the exact interface for a single faithful letter action. Preserve the distinction between an exact coset and a proper containing coset. Instantiate `prop::mixed` with `lem::span`. | Recover a correcting unit at the final representative. Merge all successful local translates before any recursive continuation. |
| [7·5](Pseudo-Proofs/7_vectors/5_entries.md) | Import `../6_auxiliary/18_algorithm.md` directly and add `cor::linear` beside `cor::enumeration`. Use `lem::span`, `prop::mixed`, `prop::entries`, `prop::leaf` and `thm::ordinary` in that order. | The ordinary solver uses the original source, $2^{O(D)}N^{O(1)}$ local work and polynomially many table rows and requests. |
| [7·6](Pseudo-Proofs/7_vectors/6_affine.md) | Document the optional homogeneous-line reduction in Section 3 for this specialization. Retain the general three-cycle argument for the sharper public rate. | The preimage includes the full kernel. The computation on a local factor cannot make an unbounded number of external calls. |
| [11·4](Pseudo-Proofs/11_bounds/4_intersection.md), [12·1](Pseudo-Proofs/12_graph/1_main.md) | Keep the general faithful descent and `thm::transfer`. Preserve `thm::first` and its witness consequence. Add `thm::linear` for the complete mathematical answer, then specialize `thm::main` to the conditional witness word. | The complete-output theorem and the Lean target have distinct scopes. The measured and promised specifications share one pair of constants. |
| [Outline index](Pseudo-Proofs/README.md), [correspondence](Verification/pp.tsv) | Change the reading order and status table after updating the statements. Preserve paths and old theorem labels where their meaning survives. Update each affected entry by content. | A changed `thm::main` cannot inherit the M3 check. Mark the new statement open until its actual audit passes. Keep the M3 result linked to its own statement. |

Keep the general lemmas in Chapters 8–11. For the M4 entry point there is no need to prove the refined coordinate algorithm, the light-position theorem at the end of 6·19, the scalar solver of 6·20 or a squared-logarithm string bound. The public proof uses a cubic logarithm. The [checked string procedure](GIReduce/Bound/Window/Bridge.lean) may use any one fixed power for this milestone.

The degree calculation at the graph boundary is short. Put $\delta$ equal to the maximum row length and $D=\max(5,\delta)$. For a fixed positive integer $C$ and $\delta\le d$,

$$
 C\,2^{aD}(n+2)^{b_0}
 \le 2^{ad}(n+2)^{b_0+5a+\lceil\log C\rceil}.
$$

This follows from $D\le d+5$ and $n+2\ge2$. The previous allowance of $15a$ belongs to the enumeration exponent. If an intermediate construction uses a larger absolute floor $D_0$, replace $5a$ by $D_0a$ for that construction. The graph input never supplies this floor.

## 3. One subspace comparison and its bit cost

Use [`GI.Auxiliary.Input`](GIReduce/Auxiliary/Input.lean) for the mathematical problem. For a faithful permutation group $H\le S_s$, a projective right action with commuting algebra $C$ and explicit subspaces $U,U'$, compute the entire set

$$
 \{h\in H:\ U\rho(h)c=U'\text{ for some }c\in C^\times\}.
$$

Return empty or a compressed right coset with one representative. The current `Input.Reply` certifies the set and generator bound. Add an algorithm for recovering a unit at the chosen representative, a bit encoding, an execution proof and a bound $2^{k s}(N+2)^l$ with absolute exponents. The characteristic is included by value. Charge preparation, every failed test, restoration of lifts, compression and the serialized reply. No external intersection or vector oracle may escape this call.

### From two corrections to one span

For common rank $r>0$, take row bases $X,Y$ in dimension $m$. Replace the span condition by $LX\rho(h)c=Y$ on the space of $r$-by-$m$ matrices. The left matrix algebra uses the opposite multiplication for the right action. The right copy of $C$ commutes with it. The new dimension $rm\le m^2$ is paid once. Reject unequal ranks, and handle rank zero with the full group and the identity unit. The [specified-label test](Pseudo-Proofs/6_auxiliary/2_tables.md#6_auxiliary/2_tables::lem::specified) recovers corrections even if compression changes the chosen representative.

### Three clients of the same solver

| Client | Reuse | Missing implementation |
| --- | --- | --- |
| Mixed batches | [Pure group and transported target](GIReduce/Vector/Recursion/Auxiliary.lean), [weighted recursion](GIReduce/Vector/Weights/Enumeration/Accounting.lean), [weight bound](GITheory/Vector/Weights/Mass.lean) | Replace the [full batch scan](GIReduce/Vector/Weights/Enumeration/Batch.lean). Enumerate the right cosets of the subgroup with trivial local maps. Use the original possibly nonscalar algebra for one span per coset. |
| Principal affine calculation | [Projective transporter on the operator algebra](GIReduce/Vector/Affine/Principal/Transport.lean) | Use the scalar specialization on the existing pair of annihilator spaces. Restore the kernel and the scalar test. Prove the total number of retained letters is $O(D+\log N)$ at every caller. |
| Nonprincipal affine calculation | [Small-image test](GIReduce/Vector/Affine/Entries/Small.lean), [homogeneous action](GIReduce/Vector/Affine/Entries/Homogeneous.lean), [even component](GIReduce/Vector/Affine/Entries/Even.lean), [parity](GIReduce/Vector/Affine/Entries/Parity.lean) | Enumerate only a certified small image. For a large natural alternating factor, solve a line comparison on its natural letters. Join the even and odd answers when needed and pull back the kernel. |

For the nonprincipal affine calculation, [the centralizer argument](Pseudo-Proofs/7_vectors/6_affine.md#7_vectors/6_affine::lem::local_affine) makes the affine action descend to the conjugation image. In row convention the lift
$$
 (v,z)\longmapsto (v\bar g+z f_i(g),z)
$$
respects composition by the cocycle identity. The line through $(x,1)$ maps to the line through $(y,1)$ precisely when $x\bar g+f_i(g)=y$, since the last coordinate forces the scalar to be one. On a natural factor the letter degree is at most $D$. This gives a route through the existing `even_iff` equality. Keep three-cycle recognition where it is needed to produce the coordinates. The older `letterCap` and `LetterCover.cap` contain a double logarithm and need new prices.

In the potential estimate of [6·19](Pseudo-Proofs/6_auxiliary/19_light.md#6_auxiliary/19_light::lem::choose), the fixed hierarchy has total arity at most $3D_0$. Using the checked primitive bound in Section 5 on the large-arity nodes gives $\Phi(K)\le2^{291D_0}$ in place of $2^{6D_0}$. Only the absolute coefficient changes since $D_0\le\omega$.

For the mixed client, let $u=\max(D,\lceil\sqrt{\lceil\log m\rceil}\rceil)$ at a leaf of dimension $m$. Each batch $B$ has $O(u)$ letters and the index paid for its local maps is bounded by $2^{\sum_{v\in B}\ell_v}=2^{O(u+r_u^4)}$. Equal arrays first bound the number of **left** cosets. For a **right** transversal test $g(g')^{-1}\in M^\circ$. Use the merged span coset once for the continuation on the complement. The bound on the number of actual children must survive changing the implementation. Charge the weight $\omega$ using the [original source](GIReduce/Bound/Enumeration/Source/Active.lean). When $u>D$, $u^2=O(1+\log m)$, so $2^{O(\omega+u)}$ fits the required local allowance.

Prove the adapters against the **actual** fixed-row program. An abstract `Auxiliary.Solver` alone does not replace the enumeration in the [ordered branch](Isomorphism/First/Quartic/Ordinary/Elementary/External/Terminal/Order/Enumeration/Branch.lean). Either preserve the exact encoded order or prove that all downstream consumers accept the new numbering, generators and representative. Include a negative test in which two correct coset generators have different list orders.

## 4. Build the auxiliary algorithm from its restriction contract

The existing `GITheory/Auxiliary` and `GIReduce/Auxiliary` directories contain 124 and 89 Lean sources. A static traversal of direct imports from `Isomorphism.Enumeration.OfCFSG` reaches only three files in each directory. The semantic developments outside this closure deserve separate inspection. No claim about theorem dependencies or execution time follows from an import count.

Start with [6·17](Pseudo-Proofs/6_auxiliary/17_recursion.md#6_auxiliary/17_recursion::def::contract) and implement the following interfaces before the difficult representation theory.

1. An **exact answer** certifies emptiness or a full solution coset. A **restriction** certifies emptiness, success for the entire group, or containment in a proper coset. The last case can contain no successful labels. Continue the original problem on the smaller group, with its original algebras and a translated target.
2. A **normalization split** enumerates every right translate. A supplied subgroup cut follows a single translate and keeps the old forest. Prove the total product of all charged indices at fixed degree is bounded by $2^{Cs}$ along a path, including repeated normalizations after arbitrary supplied cuts.
3. A **request family** is one of the following alternatives for one invocation. Use integer inequalities on the dimension $M$ over the initial field. Recompute compressed field coordinates at each boundary.

| Family | Count and progress | How it is charged |
| --- | --- | --- |
| Terminating restriction | One, same normalized group, $M'<M$ | Contract chains before counting siblings. Only the enclosing exact problem can continue. |
| Same letters | At most $b^c$ exact requests with $b\ge2$ and $b(M')^{16}\le M^{16}$ | An orbit of size $t$ gives at most $t^2$ requests with $t(M')^2\le M^2$. Count translated subproblems and preserve the inherited forest. |
| Fewer letters | At most $2^{cs}$ requests with $4s'\le3s$ and $M'\le2^{cs}M$ | Start a fresh forest. Verify the separate terminating restriction on at most $2s/3$ letters. |

Use [`mass.permutation`](GITheory/Group/Height/Permutation.lean#L79) and [`mass.strict`](GITheory/Group/Height/Sections.lean#L88) for the chain count. Their constant 256 suffices in place of 10 in the outline. A path has $\sum_j s_j\le4s_0$ over fresh starts. Hence there are at most $1024s_0$ strict subgroup drops, and $M\le M_*:=M_0\,2^{4cs_0}$. Multiplying the same-letter inequalities gives $\prod b\le M_*^{16}$. A continuation is a sibling of the probes. Split the path weight between them once per branching restriction. Expanding contracted chains costs at most another polynomial in $M_*$. This proves the intended visit bound $2^{O(s_0)}M_0^{O(1)}$ once the individual estimates are established.

### Work by mathematical dependency

| Private PP | Existing Lean entry points | Required result |
| --- | --- | --- |
| 6·1, 6·17 | [Normalization](GIReduce/Auxiliary/Normalization/Solve.lean), [old potential](GITheory/Auxiliary/Normalization/Potential.lean), [coset checks](Verification/NormalizationAudit.lean) | Replace the $s\log\log s$ visit estimate. Preserve a forest under cuts. Prove aligned top actions, narrow independent wreath factors, the split potential $\sum m_v^2/s$ and the geometric charge at a leaf for wide steps. Produce, with lifts, the three independent parts for $\delta=1/12$. |
| 6·2, 6·6 | [Specified labels](GIReduce/Auxiliary/Projection/Specified.lean), [projection rounds](GIReduce/Auxiliary/Projection/Run.lean), [audit](Verification/ProjectionAudit.lean) | Realize the two commuting corrections, tables, evaluation of words, projection exits, dimension loss and refresh of the field and coordinates. |
| 6·3–6·5 | [Primitive actions](GITheory/Group/Primitive/Order.lean), [orbit corollary](Pseudo-Proofs/4_tables/1_labels.md#4_tables/1_labels::cor::orbit) | Construct the separating action, equivariant label lines, prescribed central characters, inverse scalar multipliers and the encoding of moving projective factors. Include characteristic two. Bound all induced dimensions, word circuits and output lengths. |
| 6·7–6·9 | [Common descent](GIReduce/Auxiliary/Common/Driver.lean), [prescribed operators](Verification/PrescribedAudit.lean) | Preserve both physical lifts and their histories through strict descent. Supply the sign reduction, fixed rectangle, proper relaxation and moving-center tests. |
| 6·10–6·14 | [Paths](Pseudo-Proofs/6_auxiliary/10_paths.md), [synchronization](Pseudo-Proofs/6_auxiliary/13_synchronization.md), [component interface](Pseudo-Proofs/6_auxiliary/14_components.md#6_auxiliary/14_components::def::requests) | Prove path and endpoint tests, simultaneous Frobenius/scalar constraints, subfield descent and synchronization. Charge the component subspace over the base field. Prove each request fits exactly one allowed family. A side restriction can shrink an algebra while leaving every group label possible. |
| 6·15–6·16 | [First quotient](GIReduce/Auxiliary/Residue/Run.lean), [layer recovery](GIReduce/Auxiliary/Radical/Recover.lean), [layer audit](Verification/LiftLayerAudit.lean) | Align the residue maps and lift through powers of the radical. Keep actual preimages. Connect all restarts to one normalized restriction, proving strict decrease before invoking the terminating same-letter case. |
| 6·17–6·18 | [Recursion](Pseudo-Proofs/6_auxiliary/17_recursion.md), [one span](Pseudo-Proofs/6_auxiliary/18_algorithm.md#6_auxiliary/18_algorithm::lem::span) | Close the exact solver with no recursive service premise. Apply the matrix-space construction in Section 3. Check the deterministic bit program against its mathematical result. |

The current [`normalize_bound`](GIReduce/Auxiliary/Normalization/Solve.lean) gives $2^{8+118s\,\mathrm{loglogUp}(s)}$. Its terminal decomposition into alternating factors also differs from the narrow wreath products in 6·1. Establish the new output invariant before reusing any of the old descent code. Treat 6·10–6·14 and the executable versions of 6·1 and 6·4 as early feasibility tests.

## 5. A smaller primitive-group obligation for the private proof

This is a proposed proof to check in Lean. It replaces two uses of the HLM base bound on the M4 route. The stronger results used by later chapters can keep their references.

For 6·1 it suffices to pay $O(t)$ bits to trivialize a primitive action on $t$ children missing the alternating group. [`GI.Primitive.order`](GITheory/Group/Primitive/Order.lean) already gives $2^{97t}$. The small degrees below the fixed cutoff have the same type of bound.

For 6·3 we need an ordinary coloring with trivial stabilizer inside each such primitive group, of total multinomial cost $O(n)$ over disjoint, individually fixed blocks. A short description of the coloring suffices. Here is a way to obtain it without requiring a base of size $\sqrt b$ on a block of size $b$.

1. For a primitive action that is not doubly transitive, take $S$ to be the block. For $m=|S|>2^{96}$ use the relation in [`order_nondouble`](GITheory/Group/Primitive/Order.lean#L21). Retain the set from [`small_set`](GITheory/Group/Primitive/Base.lean) before the cardinality estimate. Mark these points individually. Its distinguishing property makes their pointwise stabilizer trivial, and $h(m)|B|\le2m$ for the marked set $B$, where $h(m)=1+\lfloor\log m\rfloor$.
2. In the doubly transitive case, choose an inclusion-minimal good subset $S$ as in [`double_order`](GITheory/Group/Primitive/Double.lean). Color membership in $S$. The restriction of its setwise stabilizer is [injective](GITheory/Group/Primitive/Replacement.lean#L62). For $m>2^{96}$, the [remaining group](GITheory/Group/Primitive/Deletion.lean) is doubly but not triply transitive. Pick the [small triple orbit](GITheory/Group/Primitive/TripleOrbit.lean) with representative $(a,b,c)$ and mark those three points individually. By [`restrict_respects`](GITheory/Group/Primitive/Restriction.lean#L78), an element fixing that triple preserves the selected ternary relation. Apply [`Ternary.many`](GITheory/Group/Primitive/TripleCount.lean) and `small_set` to the relation. Fixing the resulting points forces the identity on $S$, hence on the block.
3. For either case with $m\le2^{96}$, mark all of $S$. In every case the union of marked points has size $q\le m$ with $q h(m)\le97m$. Retain the membership bit and a marked bit at every point. For a mark numbered $j\in\{1,\ldots,q\}$ add a self-delimiting code of at most $3h(j)$ bits, for instance $h(j)$ ones, a zero and the binary digits. Reuse indices between blocks. The total length per block is at most $2b+3q h(m)\le293b$. Every ordinary coloring with the same histogram has this length and a unique decoding in point order. Hence its multinomial cost fits the existing $400b$ allowance.
4. For the second primitive use in [`lem::bottom`](Pseudo-Proofs/6_auxiliary/3_representations.md#6_auxiliary/3_representations::lem::bottom), use the coloring for the smaller projection. If its orbit agrees with the larger orbit, the larger stabilizer is nontrivial. A binary refinement marking one point moved by that stabilizer separates the orbits. Its extra cost is at most $b$. Keep the existing sign and diagonal tests.

Only the existence proof chooses $S$, the tuple and the marked set. The algorithm enumerates all allowed histograms and colorings once, as in [`thm::universal`](Pseudo-Proofs/6_auxiliary/3_representations.md#6_auxiliary/3_representations::thm::universal). In particular no procedure for finding a minimum base becomes a new hypothesis.

## 6. Recheck the cost of the installed program

Use the existing [`Scales.W`](GIModel/Cost.lean), with $W=2^D$, and retain $P=2^{r_D^2}$ for short requests. [`P_le_W_pow`](GITheory/Bound/Cost/Scale.lean#L120) gives $P\le W^{64}$. The stronger comparison $P\le W$ fails already at $D=5$. Use the actual fixed power in each composition. Neither `Scales.F` nor the M3 `workScale` is bounded by a fixed power of $W$ for unbounded $D$.

Preserve the three separate fields of [`Query.Limits`](GIReduce/Bound/Enumeration/Prices.lean). Local work uses $W$, while the call count and record lengths use $P$ where permitted by the current contract. A bound on record length cannot be used to enlarge the branching factor at every recursive depth. Reuse the [tree estimate](GITheory/Bound/Intersection/Recurrence.lean#L123) with a local price of $W^k$ once the new program has a bound on actual visits.

Use the M3 imports to locate potential costs, then trace each one in the implementation. Determine which values the program actually writes, enumerates or uses for fuel. A large mathematical upper bound can be harmless when stored in binary. A unary budget or a loop over all labels requires its own size bound.

| M3 location | Work required for M4 |
| --- | --- |
| [Short domains](GIReduce/Bound/Enumeration/Window/Price.lean), [machine](GIMachine/Window/Enumeration/Price.lean), [tree](GITheory/Bound/Enumeration/Tree.lean) | Use the intermediate `.W` bound before the final weakening. Keep the verified window algorithm with its fixed polynomial in the logarithm. At $s+2\le P$ or rejected degree $v\le P^k$, $\log^\nu(v+2)=O(r_D^{2\nu})=O(D)$ for fixed $k,\nu$. The [fixed-power estimate](GITheory/Bound/Cost/Scale.lean#L98) suffices. Accepted children have $v^4\le s^3$. At an internal node $P<s+2$ absorbs the branching overhead. |
| [Projection](GIReduce/Bound/Enumeration/Projection.lean), [small covers](GIReduce/Bound/Small/Elementary.lean#L91), [inflated packets](GIReduce/Bound/Enumeration/Inflation/Scale.lean) | The affordable case already bounds its factorial product by $W$ before the final weakening. Keep that proof. Rebuild `projectedCap` and the packet lengths at $W^kN^l$. For $D'=D+2+\lceil\log N\rceil$, use $2^{D'}\le8WN$ for $N\ge1$. Check the caller at each inflation. |
| [Numbered sections](Isomorphism/Enumeration/Tables/Listed.lean), [primitive labels](Isomorphism/Enumeration/Tables/Labels.lean), [prepared traversal](Isomorphism/Enumeration/Tables/Prepared.lean) | The default locator numbers the whole section. Use a fixed cutoff $P^k$ derived from [`Factors.aut`](GITheory/FPT/Estimates.lean), with direct enumeration below it. For larger natural alternating sections use the [priced three-cycle finder](GIReduce/Table/Fixed/Coordinates/Search.lean) and [coordinate locator](GIReduce/Table/Fixed/Coordinates/Locator.lean). Implement the natural case through the table and reconstruction programs. Preserve correlations and the hidden kernel. |
| [Moving factors](GIReduce/Vector/Homogeneous/Enumeration/Terminal/Chief/Recognition.lean), [physical counters](Isomorphism/Enumeration/Chief/Prices.lean), [ordinary search](GIReduce/Bound/Enumeration/Ordinary/Search.lean) | Replace a full regular orbit by a capped orbit, an order comparison or a quotient recognition procedure. The [faithful-domain detector](GIReduce/Bound/Height/Detect/Recognize.lean) needs a faithful domain. Avoid constructing a factorial-size domain to meet this hypothesis. Keep comparisons of order bit lengths separate from actual lists of that order. |
| [Packed letter bounds](GIMachine/Enumeration/Affine/Letters/Scale.lean), [nonprincipal scan](GIReduce/Vector/Homogeneous/Enumeration/Nonprincipal.lean), [mixed clock](GIReduce/Vector/Weights/Enumeration/Price.lean) | Install the three clients of Section 3. Replace $s!$, the generic automorphism scan and the $D r_D$ clock wherever the corresponding action can be large. A scan is valid when its **own** size fits, for instance $s!\le 2^D$ if $s\lceil\log(s+2)\rceil\le D$. Include visits before duplicate removal. |
| [Final installation](Isomorphism/Enumeration/Install.lean), [joint evaluation](Isomorphism/Enumeration/Evaluator.lean) | Prove the new counterparts of the lifted table, ordered labels and fixed row. Recheck execution, stack and address charges on these programs. At graph level discharge all intermediate interfaces internally and normalize once. |

Keep `eta`, the logarithm of the factorial up to rounding, where a fixed polynomial in it is sufficient. Investigate each occurrence of `old_work_le`, `factorial_le_work`, `projectedCap`, `letterCap`, `scaled_factorial` and `2 ^ (k * eta d)` in dependencies of the new program. Record either the stricter proof, the smaller replacement or the reason the declaration does not contribute to the runtime. A bound with a fixed sporadic constant is allowed only after deriving that constant internally and confirming the program has no instance-dependent advice.

## 7. Implementation order

After A, start B and C. Define the restriction interface early in D so the forest and the representation lemmas can proceed separately. Complete E using C and D. Start F as soon as B fixes the prices for table calls. G joins B, E and F. H and I close the theorem and its independent checks.

The first deliverable after the PP changes is a small complete example of the new interface. Implement the known-label correction and a bounded scan under a proved small-order condition. Use it to solve a real mixed row, including serialization and the charge on rejection. Keep the general theorem open until the unrestricted span solver replaces that condition.

| Order | Proposed module or directory | Completion test |
| --- | --- | --- |
| A | `GIModel/SingleExponential.lean`, `Isomorphism/SingleExponential/{Budget,Evaluator}.lean` | Define `SingleExponentialBudget` and `UniformSingleExponentialGI`. Derive both formulations for a fixed program, prove monotonicity and remove the coefficient. Prepare an independent literal type check. |
| B | `GITheory/Bound/SingleExponential/`, `GIReduce/Bound/SingleExponential/` | Close short domains, the faithful recurrence and affordable scans. Expose the remaining typed requests and record which local programs still require replacement. |
| C | `GIReduce/Auxiliary/SingleExponential/{Input,Correction,Small,Span}.lean`, `GIMachine/Auxiliary/SingleExponential/` | Prove the row-space conversion, required reply data and one charged small instance. Test rank zero, unequal ranks, a nontrivial correction and a nontrivial kernel. |
| D | `GITheory/Auxiliary/SingleExponential/{Forest,Coloring,Recursion}/` | Prove the retained-forest charge, the coloring result of Section 5 and the visit bound for the restriction interface. Check translated right cosets and field extension degrees. |
| E | `GITheory/Auxiliary/SingleExponential/`, `GIReduce/Auxiliary/SingleExponential/` and corresponding bit programs | Build the dependency table in Section 4 through the normalized restriction. Close the exact two-correction algorithm and then the charged span theorem. Query records, lift words, stages and restart counts all need explicit bounds. |
| F | `GIReduce/Table/SingleExponential/`, `GIMachine/Table/SingleExponential/` | Install small and natural coordinates and charge a full lifted table. Test a large alternating image with nontrivial denominator, diagonal factors and an empty transporter. Start after B, independently of the auxiliary recursion. |
| G | `GIReduce/Vector/SingleExponential/`, `GIMachine/SingleExponential/` | Use the span solver in all selected clients. Recheck the fixed row, labels, lift ordering, restoration of the full coset, mixed tree and request sizes. Combine B, E and F. |
| H | `Isomorphism/SingleExponential/{Install,Controller,OfCFSG}.lean` | Close the execution proof and both graph clauses. Export only the classification-conditional result. Derive the M3 rate for this program as a one-way regression check. |
| I | `Verification/SingleExponential*Audit.lean` and `Logs/M4-*` | Independent statement, proof, program and cost checks. Refresh the proof map only for completed modules. |

Use `SingleExponential` in new names to distinguish the degree exponent from linear algebra. Keep the M3 program, logs and tests intact while changing callers. Share an earlier theorem when its hypotheses and costs fit. Factor common code only after exhibiting the two instances that will use it.

### Verification and resources

- Before substantive edits, back up the private PP and Lean sources. Keep the [Lean pin](lean-toolchain), [manifest](lake-manifest.json) and external interfaces. Reuse existing object files during development. Take a fresh backup before any final project-cache removal.
- Keep at most five subagents and at most four simultaneous guarded processes. On the 64 GiB host use [`Verification/guard`](Verification/guard) with a hard cap of 12 GiB per job, at most 48 GiB reserved and 12 GiB host headroom. Start heavy builds with two Lake workers as in the [M3 build record](https://github.com/xuda-ye-math/Graph-Isomorphism/blob/ee5674bfb57789d2c685913e68c8d7c0600ab7cf/Lean-M3/Logs/README.md). Reduce concurrency under pressure. A review occupies a slot if it invokes Lean.
- After the PP changes run the strict PP validator with dense-line checks, confirm KaTeX ran, update the item map and run `Verification/coverage --check`. The item map is a navigation aid. Check the statement, construction and cost separately.
- At A, E, G and H have an independent reviewer inspect the literal hypotheses, measured and promised quantifiers, untrusted inputs, candidate counts and executed cost. Keep unimplemented interfaces visible. At H remove all remaining service parameters. Test that adding an oracle, charging a weaker rate, swapping the existential quantifiers or dropping witness validity is detected.
- At I use [the project verification procedure](README.md#verification) with the M4 entries included in the library roots, active audit list, inventory, exact-type tests, entrypoints and replay. Check for no admitted proofs, custom axioms, unverified native shortcuts or hidden assumptions. The expected logical axioms are `propext`, `Classical.choice` and `Quot.sound`. Audit the unfolded `GI.CFSG` separately.
- Save per-module build evidence, all audit results, the exact printed type, kernel replay, source and object hashes and a summary under the M4 log names. Verify the clean build with the new inventory. Keep the public repository unchanged until the release step is requested.

M4 is complete only when one closed Lean implication from `GI.CFSG` proves Section 1 for the actual program and the independent checks pass. Success at the auxiliary theorem or a conditional composition with pending services is an intermediate result.
