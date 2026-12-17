# Graph Isomorphism at Bounded Maximum Degree is FPT

## Revision plan for the proof outline and the paper

16 December 2026 · [Published baseline at 57898f1](https://github.com/xuda-ye-math/Graph-Isomorphism/tree/57898f1228fd704b6cc31b95c5a5f9798f000416) · [Five-part plan](PLAN.md) · [Outline](../Pseudo-Proofs/README.md) · [Manuscript](main.tex)

**Earlier six-part draft, 16 December 2026.** This plan records the cubic-logarithm argument with witness output, whose proofs ended in Chapters 12, 16 and 20. The [current manuscript](README.md) follows the [squared-logarithm plan](PLAN-LOG-SQUARED.md), which adds both automorphism groups and completes the last proof in Chapter 24. The [M2 theorem](../Lean-M2/Isomorphism/Quartic/OfCFSG.lean#L109) is a separate conditional result.

[Target](#target) · [Transfer](#one-transfer-theorem) · [Outline](#the-twelve-chapter-outline) · [Shorter arguments](#four-opportunities-to-shorten-the-proof) · [Lean](#what-to-borrow-from-lean) · [Paper](#the-six-part-paper) · [Review](#writing-and-review-order)

## Target

Use binary logarithms. The target for every $n,d\ge0$ is a single deterministic algorithm on the two graph presentations with a vertex bijection on positive instances and bit bound

$$
T(n,d)\le C\,2^{a\lceil\log_2(d+2)\rceil^3}(n+2)^b .
$$

The constants are absolute and the program reads no degree promise. State the equivalent unshifted bound only in Theorem 1.

Keep the all-input statement in [1·1](../Pseudo-Proofs/1_model/1_target.md) and Chapter 2. Use the measured maximum row length $\delta$ of the two inputs, zero on the empty pair, and $D=\max(5,\delta)$. Charge input, computation and output. An internal budget $C2^{a\lceil\log_2(D+2)\rceil^3}(n+2)^b$ covers all orders and degrees, including $d=0$ and $n=0,1$. For $d\ge 2$, the internal logarithm is $O(\log d)$ and $2^{(\log_2 d)^3}=d^{(\log_2 d)^2}$. Absorb the constant by increasing the exponent of $n$ for $n\ge2$. The program reads only the graph words.

Two checks belong immediately after the theorem. The bound is polynomial whenever $\log(d+2)=O((\log(n+2))^{1/3})$. For $d=n-1$ it gives the general cubic logarithmic scale. Neither implication establishes a polynomial algorithm for unrestricted graphs.

## One transfer theorem

The old [Chapter 12](chapters/12-intersection.tex) varies the cost of a subspace test on up to $O(d)$ letters. Even a linear exponent in that number of letters is too expensive here. Change the quantity being varied to the local work of **ordinary transport on a simple module with a permutation source**. Prove one graph recurrence and use it three times.

Use $d\ge5$ within group calculations. The designated group $G$ belongs to $\widehat\Gamma_d$, meaning that every simple composition factor embeds in $S_d$, including cyclic factors. Use $\Gamma_d$ only where the condition on nonabelian factors suffices. Keep [the section lemma](../Pseudo-Proofs/2_groups/1_presentations.md#2_groups/1_presentations::lem::section) and allow an arbitrary kernel on a presenting permutation cover. Write $r_d=\lceil\log_2(d+2)\rceil$ and keep the current $\mathfrak q_d=2^{r_d^2}$ for the scale of explicit records. Let $N\ge16$ bound the explicit input, including cover degrees, dimensions, $d$ and the characteristic by value. Keep the following estimates separate.

| Quantity | Bound | Where to check it |
| --- | --- | --- |
| Source degree and intermediate records | $(\mathfrak q_d N)^{O(1)}$ | Restriction, field changes, copies of covers and pullbacks |
| Number of external requests and length of each | $(\mathfrak q_d N)^{O(1)}$ each | Count actual occurrences, including adaptive choices |
| Local work outside those requests | $2^{O(\mathsf F(d))}N^{O(1)}$ | Coset enumeration, matrix calculations and all internal transport |
| Faithful degree of the auxiliary group $Z$ | $(d+2)^{O(1)}(1+\log N)^{O(1)}$ | Short requests in sections of $(G\times Z)\wr S_q$, $1\le q\le d$ |
| Faithful degree of the structural factor $B$ | $(1+M)(d+2)^{O(1)}(1+\log N)^{O(1)}$ | $M$ bounds the individual kernel log orders. Keep its exponent one. |

**Input to the replaceable routine.** Two vectors in a genuine simple prime-field module for a section of the designated group. Its inflation is a subquotient of copies of the conjugation module of a single elementary abelian normal section of a permutation source of the stated degree. A source is needed for the estimate, even when the algorithm need not inspect it. Allow compatible tables on the original base or short intersections with the degree bound above. Return emptiness or a compressed source subgroup and one right representative on the original cover. Preserve both actual projections and their correlation.

**Structural outputs.** In [11·2](../Pseudo-Proofs/11_bounds/2_reduction.md#11_bounds/2_reduction::def::pass) a request uses a section of $(J\times B\times Z)\wr S_q$. For initial top $Q$ keep $\log\lvert J\rvert\le\log\lvert Q\rvert+M+(d+2+\log N)^{O(1)}$. When $Q=1$, supply the cyclic normal subgroup $A$ with $\log\lvert J/A\rvert\le(d+2+\log N)^{O(1)}$. Show that $B,Z$ are in $\widehat\Gamma_d$ and faithfully represented at the degrees in the table. Keep these statements when substituting a second pass.

**Output of the transfer.** For each fixed implementation, prove the graph time $2^{O(r_d^3+\mathsf F(d))}(n+2)^{O(1)}$ in the working degree. No invocation of the local routine may call this graph result. The transfer includes the cost of recovering a witness and the final simulation on words.

| Instantiation | Local proof | Result |
| --- | --- | --- |
| First FPT proof in Chapter 12 | [Enumerate on one batch](../Pseudo-Proofs/5_positions/4_ordinary.md#5_positions/4_ordinary::lem::elementary_span) and return a single coset. | $\mathsf F(d)=d\log(d+2)$ |
| Single-exponential proof in Chapter 16 | Substitute [one subspace comparison](../Pseudo-Proofs/6_auxiliary/18_algorithm.md#6_auxiliary/18_algorithm::lem::span) in the same batch. | $\mathsf F(d)=d$ |
| Main proof in Chapter 20 | Use [linear covers](../Pseudo-Proofs/7_vectors/3_coordinates.md#7_vectors/3_coordinates::prop::reduce) and solve the [scalar problem](../Pseudo-Proofs/6_auxiliary/20_scalar.md#6_auxiliary/20_scalar::thm::scalar). | $\mathsf F(d)=r_d^3$ |

All three proofs use the alternating quotients, permutation sources and fourth-power labels. The first two use the same coordinate groups. In the last proof the group may be restricted further and lifted before comparing lines. The two scalar checks are performed in the genuine actions.

## The twelve-chapter outline

Keep the [current organization](../Pseudo-Proofs/README.md), the numbering 1·1 through 12·1, and the direction from prerequisites to consequences. There are 53 numbered files and a bibliography. The proposed split adds nine numbered files. The new names below are working names. Preserve the useful public anchors by restating their mathematical conclusions with the new hypotheses. Remove obsolete statements once all their users have moved.

| Outline | Work to do | Test before proceeding |
| --- | --- | --- |
| [1·1](../Pseudo-Proofs/1_model/1_target.md)–1·2 | Specify the two parameter ranges, input validation, witness and one uniform bit model. Retain the rules for adding costs and counting a tree by equal shares. | A branch can spend local time without creating that many child requests. |
| [2·1](../Pseudo-Proofs/2_groups/1_presentations.md#2_groups/1_presentations::lem::binary)–2·4 | Use the **cubic** logarithmic bound on binary strings and products. Keep the decision-to-full-coset proof. Rewrite [the size conventions](../Pseudo-Proofs/2_groups/3_services.md#2_groups/3_services::def::sizes) and the substitution lemmas. | A fixed but unspecified quasipolynomial exponent no longer suffices. Separate the underlying section, arbitrary presentation kernel and faithful auxiliary action. |
| New `2_groups/5_compact.md` | Give a common small faithful action for automorphisms and translated coordinates of identified copies. | Every identically typed factor uses the same choices. Prove composition and faithfulness on two copies of the domain. |
| [3·1](../Pseudo-Proofs/3_algebra/1_fields.md#3_algebra/1_fields::prop::module_factors)–3·2 and new `3_algebra/3_models.md` | Keep arbitrary matrix lists and solvable scalar tests. Build the listed linear cover or certify the small-order alternative. | Bound the search in the input table size. Keep the characteristic by value. A succinct list of generators alone gives no table-size guarantee. |
| 4·1–4·2 (now through [4·4](../Pseudo-Proofs/4_tables/4_match.md#4_tables/4_match::thm::tables)) | Keep the sparse label computations. Send short requests on the compact auxiliary domain and lift every answer to the original cover. | A large internal table must never become a faithful recursive degree. |
| [5·1](../Pseudo-Proofs/5_positions/1_support.md#5_positions/1_support::lem::residual)–5·4 | Separate the support threshold from the local log orders. Retain compatible entries, the exact restoration proof and the elementary local-position algorithm. | Provide both the old uniform bound and the weighted version below. |
| New 5·5–5·9 | Prove the fixed-position theorem through frames, linear structure, movement, a supplement and a recursion count. | Full cosets with arbitrary commuting coefficients, with exponent $O(W+R^3)$. |
| [6·1–6·18](../Pseudo-Proofs/6_auxiliary/18_algorithm.md#6_auxiliary/18_algorithm::lem::span) | Preserve the auxiliary subspace proof. Record its exact interface for any faithful permutation group of degree $s$. | Time $2^{O(s)}$ times a polynomial. The coefficient algebra can be nonscalar. |
| New `6_auxiliary/19_light.md` and `6_auxiliary/20_scalar.md` | Extract the light case from 7·5, then combine it with the fixed-position theorem at a scalar root. | Give the two distinct input contracts. Every recursive call from a scalar root has the weaker light input requirements. |
| [7·1](../Pseudo-Proofs/7_vectors/1_slots.md)–[7·4](../Pseudo-Proofs/7_vectors/4_sources.md#7_vectors/4_sources::thm::cost) | Retain the chief-algebra reduction, short alternating quotients and simultaneous source bound. Change the cutoff and split the construction of the fourth-power labels from their price. | Price the distinct factors on the original module before taking the fourth power. Establish $W+R^3=O(r_d^3+\log N)$. |
| [7·5](../Pseudo-Proofs/7_vectors/5_entries.md#7_vectors/5_entries::prop::leaf)–[7·6](../Pseudo-Proofs/7_vectors/6_affine.md#7_vectors/6_affine::thm::vector) | Give the elementary first proof and the sharp implementation of the same ordinary routine. Use conjugate displacements for affine transport. | Restore the scalar on the original vectors. Count every table and every ordinary request. |
| [8·1–8·3](../Pseudo-Proofs/8_height/3_closure.md) | Keep the height potential and its induction. | Distinguish the height charge from the log order of nonabelian composition factors in Chapter 5. |
| [9·1–9·4](../Pseudo-Proofs/9_structure/1_matching.md) | Rebuild the faithful row actions on compact domains and follow them through alignment and restriction. | Test paired rows on a diagonal subgroup. The returned pair has one common lift. |
| [10·1–10·3](../Pseudo-Proofs/10_abelian/3_preliminary.md#10_abelian/3_preliminary::thm::heavy) | Separate direct and split restoration. Prove invariance under isomorphisms of the underlying group pairs. | Charge $bu\le M$ only where the split proof provides it. Retain the current constants until all inequalities have been checked together. |
| [11·1–11·4](../Pseudo-Proofs/11_bounds/4_intersection.md#11_bounds/4_intersection::thm::faithful) | Trace all tasks through both structural passes, cyclic kernels, the small cases and the new stopping rule. | State the transfer before using either local implementation. Show a polynomial bound on all visits after charging the degree factor. |
| [12·1](../Pseudo-Proofs/12_graph/1_main.md#12_graph/1_main::thm::main) | Apply the transfer twice. Retain rooted flags, component matching and recovery of the graph map. Recompute the polynomial window. | Verify tiny inputs, disconnected graphs, uneven valencies and the returned permutation in the input numbering. |

### Where to put the new dependencies

The first bound uses the general batch argument of 6·19 but none of 6·1–6·18. See the [reading order](../Pseudo-Proofs/README.md#reading-order) for the later bounds.

| New file | Principal prerequisites | First use |
| --- | --- | --- |
| 2·5 | 2·1–2·3 | 3·3, compact table actions in 4·2 and rows in 9·1 |
| 3·3 | 2·5, 3·1 | Classical blocks in 5·6–5·7 and coordinate covers in 7·3 |
| 5·5 | 3·1, 5·1–5·3 | Frame conditions in 5·7–5·9 |
| 5·6 | 2·2, 2·5, 3·3 | Movement and the upper action in 5·7–5·8 |
| 5·7 | 3·3, 5·5–5·6 | Residual estimate in 5·8 |
| 5·8 | 5·1, 5·5–5·7 | Named positions in 5·9 |
| 5·9 | 3·2, 4·1, 5·2–5·5, 5·8 | Span at the scalar root in 6·20 |
| 6·19 | 5·1–5·4, 6·18 | Complementary rows in 6·20 |
| 6·20 | 5·1–5·4, 5·9, 6·19 | Sharp coordinate entries in 7·5 |

At 2·3 specify a numerical degree requirement for a short request. Construct the action meeting that requirement later in 2·5. At 5·9 enumerate the small batch and apply the unit test of 5·2. This keeps the subspace theorem of 6·18 out of the fixed-position proof. Split the local price from the conditional reduction in 11·2, so that the transfer has no hidden use of its sharp implementation.

### The compact actions

For $T$ a nonabelian simple section, write $\mu(T)$ for its minimum proper subgroup index. Keep the natural model for $A_j$, $j\ge7$. For the other factors obtain the multiplication table from the existing quotient algorithms and the listed-size bound. Enumerate generating quadruples to find a maximal subgroup of minimum index. Its normalizer is itself. Its orbit under the whole automorphism group has size at most $\mu(T)\lvert\operatorname{Out}(T)\rvert\le3\mu(T)\log_2\mu(T)$. The action is faithful since the inner subgroup acts faithfully and has trivial centralizer in the automorphism group. Construct once per type and restrict to the actual transitions. In right-action notation $i_b(x)=b^{-1}xb$, encode $x\mapsto x^\alpha b$ by $(\alpha,\alpha i_b)$. The second coordinate recovers the translation relative to the first. Show explicitly how permutations of the copies are included.

Audit every use of the old domain $\Delta(T)$. Retain large local copies for computations such as multiplication, sparse strings and membership. Use the compact action $Y(T)$ when representing the abstract group faithfully for an intersection. A conjugacy orbit of subgroups need not carry the original labels. This distinction is essential in the second pass.

### The main new proof in 5·5–5·9

Fix $k$ individually named positions, listed $L_i\le\mathrm{GL}_{n_i}(q_i)$, a correlated subgroup of their product, a projective action of the ambient product with commuting disjoint lifts and a commuting unital algebra. The problem is to transport cyclic subspaces and recover the full coset. Write

$$
w_i=n_i\lceil\log_2 q_i\rceil,\qquad W=\sum_iw_i,\qquad
R\ge\max\{3,\lceil\log_2(k+2)\rceil,\max_i w_i\}.
$$

Keep the existing $\beta(H)$, the product of the orders of the nonabelian composition factors with multiplicity. We need bounds on $\log\beta(H)$. For a subgroup $Y$ put

$$
g(Y)=\sum_i \bigl(\dim[V_i,Y]+\operatorname{codim} V_i^Y\bigr),\qquad
K=\langle Y\le H\mid Y=Y',\ g(Y)\le4R\rangle .
$$

Here $V_i$ is the natural space at a position. It may have a different characteristic from the space being transported. The following five files should be written and read as a unit.

1. **`5_frames.md`.** Give ordered bases for the moved subspaces and the annihilators of the fixed subspaces. Prove that at most $4R$ vector and covector marks suffice. Construct the subgroup whose differences factor through these spaces, take its last derived subgroup, and prove both inclusions in the construction of $K$. Adapt the marked-row separation argument of [5·2](../Pseudo-Proofs/5_positions/2_lifts.md#5_positions/2_lifts::thm::separate) with its auxiliary marks, including the single extra regular point when needed. Distinguish constructing a subgroup with bounded movement from testing a tuple stabilizer.
2. **`6_components.md`.** Pass to the semisimplified coordinate modules, remove the common solvable kernel and decompose geometric constituents into primitive blocks. Isolate a normal layer with a central extension of a product of simple groups after the solvable kernel is removed. Bound every nonalternating nonabelian simple section above this layer by log order $O(\log^2(R+2))$. Prove separately that a direct-product quotient of a faithful irreducible linear group has at most $O(\log\dim X)$ nonabelian simple coordinates. If a transitive-group estimate is shared with 7·4, put that estimate in Chapter 2. Avoid a dependency from 5 to 7.
3. **`7_movement.md`.** Construct permutable families of disjoint $A_5$ or projective images of $\mathrm{SL}_3$ blocks and treat the bounded-rank and finite exceptions. Choose two-generated perfect lifts $Y_v$ simultaneously for all the coordinate modules. Use finite-field multiplicities and record the field of the endomorphism ring at each step. Bound both movement and fixed-space codimension on an extension by the dimensions of its nontrivial composition factors. Prove
   $$
   \sum_v(\log\lvert T_v\rvert)\,g(Y_v)\le C\sum_i n_i^2\log q_i .
   $$
   The passage back through the solvable kernel needs its own argument in arbitrary characteristic.
4. **`8_supplement.md`.** Prove $\log\beta(H/K)=O(W)$. Use a supplement meeting $K$ in a nilpotent subgroup to reduce to the case of no eligible nontrivial perfect group. There $g(Y_v)>4R$ pays for the central layer by the preceding display. Treat the group above it separately. In the inverse image of its socle modulo the radical, record the active factors on simple constituents via full inverse images. Lifts in this group need not commute. For alternating families with $b_v$ blocks and $k_v$ active blocks, prove
   $$
   \sum_v b_v k_v\le \left(\sum_v k_v\right)^2\prod_v\binom{b_v}{k_v}.
   $$
   Use the direct-product quotient estimate to charge the right side to the dimension of the corresponding family of constituents. For the other factors use $\log^3(R+2)=O(R)$. Finally bound each orbit of simple factors by $R^2$ using the kernel of one fixed coordinate. Include the permutation action on the orbits and the solvable outer part. For the algorithm reuse [the selection lemma in 5·1](../Pseudo-Proofs/5_positions/1_support.md#5_positions/1_support::lem::selection). It already constructs a solvable $J_0$ with $[S:KJ_0]\le\beta(S/K)$ for any normal $K$. Use the nilpotent-intersection supplement for the estimate alone.
5. **`9_named.md`.** At remaining weight below $R^2$ enumerate the product locally. Otherwise collect a seed of weight in $[R^2,R^2+R)$ and adjoin at most $4R$ more positions. Since $\log\lvert L_i\rvert\le Rw_i$, the batch costs $2^{O(R^3)}$ locally. All frame images together have at most $2^{O(R^2)}$ choices, including a regular mark of cost at most $R^2$ bits. Store the results of the complementary calls by row and tuple image before scanning the local group. Prove that the node makes only $2^{O(R^2)}$ genuine child calls. Every child loses weight at least $R^2$. This gives total cost $2^{O(W+R^3)}$ times a fixed polynomial, including exact restoration, and returns a full coset. Record how ambient actions and coefficient bases stay polynomial in the original data.

The proof of the supplement estimate deserves the first independent mathematical review. A bound $O(W\log R)$ or a factorial loss in the number of positions would compromise the absolute polynomial exponent in the graph order.

## Four opportunities to shorten the proof

These are proposed simplifications of the route in the working material. Verify the hypotheses at each use before deleting the corresponding longer argument.

### 1. A single source condition for ordinary and affine calls

Preserve the simple-quotient chain, the full-translation correction and the fixed-point test in [7·6](../Pseudo-Proofs/7_vectors/6_affine.md). In the remaining faithful irreducible case prove that a minimal normal subgroup is nonabelian. For a listed factor take a nonidentity element $t$. In a large alternating factor take a commutator with a noncommuting three-cycle, so $t$ moves at most six letters. Its full conjugacy orbit $\mathcal U$ has size polynomial in $\mathfrak q_d N$, including the orbit of its factor.

For a right affine action with linear part $\rho$ use

$$
D_x(t)=x^t-x,\qquad D_x(t)\rho(g)=D_{x^g}(t^g).
$$

The group generated by $\mathcal U$ is nontrivial and normal, so its common linear fixed space is zero. Matching all the displacements is equivalent to matching the vector. For each ordered pair of conjugates solve ordinary transport in the **full** simple linear image first, then impose the row image by orbit restriction. Simplicity need not survive restriction to a row stabilizer. Check ternary closure on the pairs of conjugates and displacement vectors. Count $\lvert\mathcal U\rvert^2$ ordinary calls and one table. This avoids a separate exponential computation on the natural alternating degree.

For [11·3](../Pseudo-Proofs/11_bounds/3_small.md#11_bounds/3_small::thm::small), let $\pi:Y\to H$ be the permutation cover and $U/U'$ the elementary layer. On the subgroup of pairs agreeing modulo $U$, the linear part of the affine action comes from conjugation by one coordinate. With that coordinate first, the source on the disjoint union of two copies of the domain of $Y$ is

$$
  (\pi^{-1}(U)\times 1)/(\pi^{-1}(U')\times 1).
$$

Restrict the acting subgroup and carry this module through each subquotient. The two conjugations agree on the layer because it is abelian. Run all short requests over the faithful irreducible image with [the direct small-domain algorithm](../Pseudo-Proofs/11_bounds/3_small.md#11_bounds/3_small::lem::irreducible). Check the remaining entry points in 10·1–11·2 in the same way. Delete the separate unsourced small-dimension clause only once the list is complete. This prevents a call back to the theorem on small logarithmic order.

There is a short fallback if a genuinely unsourced call remains with $m\le(d+2+\log N)^C$. At most $\log m$ original slots occur, each with $\log\mu(T)\le\log d$. Their total is $O(r_d\log m)=O(r_d^2+\log N)$ by the inequality $2xy\le x^2+y^2$. This gives the same price in the next argument. Keep this clause only if an actual caller requires it.

### 2. One estimate for every homogeneous dimension

At a leaf of dimension $m$ retain the [short quotient](../Pseudo-Proofs/7_vectors/2_alternating.md#7_vectors/2_alternating::prop::short) constant 32, the at most $m^{132}$ labels and $m^{264}$ ordered pairs of [7·3](../Pseudo-Proofs/7_vectors/3_coordinates.md#7_vectors/3_coordinates::lem::labels). Work with the fourth power only after identifying the source factors. Replace the old test $\log m\le d^5$ by the local cutoff

$$
  \rho_*=\lceil\log_2(d+2+\lceil\log_2 m\rceil)\rceil.
$$

For a retained union of size at most $\rho_*$ use permutation matrices over the binary field, with a separate two-letter sign action if necessary. For larger unions fix the corresponding slots. Their number $l$ satisfies $l\rho_*\le128\log m$ and $l\le\log m$. Hence $\log(l!)=O(\log m)$. For each fixed union take the alternating groups on its atoms of size at least five. Enumerate the bounded parity and small-atom choices in the actual image. All emitted letters together cost $O(\log m)$.

For every remaining listed simple factor $T$ either discard the local action by paying log index $O(\log\mu(T))$ or restrict to the inner subgroup and take a listed linear cover with scalar kernel. In the second case prove $h\log Q=O(\log\mu(T))$ and $h^2\log Q\le64\log\lvert T\rvert$ for the high-dimensional classical models. Exhibit the row subgroup in an embedded $\mathrm{SL}_j(q)$ and the transitive action on its nonzero characters. This gives $\mu(T)\ge q^{j-1}-1$. Use the upper unitriangular subgroup for the second bound. Give the finite search, the unitary field change, both orthogonal signs, the low-rank bound and all exceptions. Use the same models within a type.

Take cosets of the retained subgroup **inside the input group** by an orbit search. Lift the resulting correlated group by a full inverse image, including the independent scalar kernels. Prove that projection, pullback and recombination recover all solutions. Lift projective maps through the cover homomorphism. Check the genuine scalar twice, on each coordinate and after recovery of the line of the original vector.

Count each alternating letter as $w_i=1$. From [the simultaneous bound](../Pseudo-Proofs/7_vectors/4_sources.md#7_vectors/4_sources::thm::cost) on the original distinct factors, $\sum_v\log\mu(T_v)=O(\log(a+2))$ for source degree $a$. Include the total log index of all the discarded actions in this estimate plus $O(\log m)$. With $a,m\le(\mathfrak q_d N)^{O(1)}$ obtain

$$
\begin{aligned}
 k&=O(\log m),\qquad W=O(r_d^2+\log N),\\
 R&=O(r_d+\log(2+\log N)),\\
 W+R^3&=O(r_d^3+\log N).
\end{aligned}
$$

Use $R$ equal to the least admissible integer, with the empty case handled directly. The final implication uses $\log^3(2+z)=O(1+z)$. In particular even a very large homogeneous dimension needs no fallback estimate for the graph algorithm.

### 3. Use the current moving-position algorithm only on light positions

Let $b=\lceil\log_2(k+2)\rceil$. At a scalar input name all slots of weight at least $b$. The orbit of their ordered tuple costs at most $W$ bits in the logarithm. In each coset use a single outer layer of batches, each consisting of all those named slots and at most $R$ additional light positions. Every support of size at most $R$ is covered. If one kind of position is absent, go straight to the solver for the other kind.

**The preliminary span.** After alignment, enumerate the light part of the batch at cost $2^{O(R^3)}$. Since the coefficient units here are scalars, the remaining comparison is equality of two ordinary subspaces. Compare dimensions and treat the zero case first. For equal positive dimension $j$, stack the two bases in $V^j$ and use the full commuting algebra $\mathrm{Mat}_j(F)$ on the copies. The cyclic space consists of all tuples in the span. Thus 5·9 computes the full comparison coset. The correcting unit for equality of the original spans can be the identity. Keep the enlarged matrix problem local.

**The complementary rows.** In every genuine call on the complement only light positions survive, now with an arbitrary commuting algebra. Apply [the existing mixed proposition](../Pseudo-Proofs/7_vectors/5_entries.md#7_vectors/5_entries::prop::mixed) with the local parameter $u=\max(5,k)$ held fixed, independent of the graph degree. The position image embeds in $S_u$, there are at most $u$ positions and the local log orders $\ell_i$ are at most $w_i^2\le b^2$. The old binary-length weight satisfies $\omega=O(\sum_i\log(2+\ell_i))=O(W)$. Hence $2^{O(\omega+u)}=2^{O(W)}$ for $k>0$. Use [6·18](../Pseudo-Proofs/6_auxiliary/18_algorithm.md#6_auxiliary/18_algorithm::lem::span) on the faithful position action after removing the local arrays. Handle a surviving letter type of size below five by freezing the small piece during alignment.

The specialized proof needs no auxiliary tree for choosing a batch. In a width class $E$ with integer width $a=\max(1,\lceil\ell_i\rceil)$ take any subset of size $f=\min(\lvert E\rvert,\max(1,\lfloor u/a\rfloor))$. A whole class has orbit one. Otherwise $\log\binom{u}{f}=O(f\log(2+a))$. For a full step, $f\ge u/(2a)$, so the remaining $O(\log^4(u+2))$ exponent is $O(f)$ since $a=O(\log^2(u+2))$. A shorter step deletes an entire width class. There are at most $O(\log^2(u+2))$ such steps on a path, and $\log^6(u+2)=O(u)$. Keep the support tables and the count of complementary calls from 7·5. Move the local definition of $\omega$ into 6·19 to remove a forward reference.

**The final index at the scalar root.** The old [residual lemma](../Pseudo-Proofs/5_positions/1_support.md#5_positions/1_support::lem::residual) assumes the threshold dominates every local log order. A heavy slot can have $\ell_i>R$. Keep the subgroup $K_R(S)$ generated by perfect groups on at most $R$ whole positions and the denominator $R$ of the [charging lemma](../Pseudo-Proofs/5_positions/1_support.md#5_positions/1_support::lem::charge). On each orbit $O$ of positions use $T_O=\max(R,\max_{i\in O}\lceil\ell_i\rceil)$ **only to bound the numerical sum**. Choose the original orbit forest once. The special nodes are independent of the threshold. The weights $\min(t,\lvert U\rvert)$ and $\min(t,5d_U)$ increase with $t$. Telescope the old numerical estimate on the tree for $O$ at $T_O$, keeping the original marks for $R$. Since the width is constant on an orbit,

$$
\log\beta(S/K_R(S))
 \le \frac{245}{R}\sum_O\lvert O\rvert T_O
 \le245\sum_i\max(1,\lceil\ell_i\rceil/R)
 \le245 W .
$$

The last step uses $\lceil\ell_i\rceil\le Rw_i$. Apply [5·3](../Pseudo-Proofs/5_positions/3_batches.md#5_positions/3_batches::prop::exact) with this index bound. Check the orbit calculation, the common unit on the complementary span, the extra regular mark and the coupled intersection in the original group. These checks are what allow a single scalar layer to suffice.

### 4. A single recurrence for all graph orders

The [old stopping rule](../Pseudo-Proofs/11_bounds/4_intersection.md#11_bounds/4_intersection::thm::faithful) allows a direct string computation at degree $\mathfrak q_d^{O(1)}$. Cubing its logarithm costs $O(r_d^6)$ in the exponent. Instead show from the two structural passes that at current faithful degree $s$ every candidate recursive degree $v$ satisfies

$$
 v\le(d+2)^C\sqrt{s}\,(1+\log(s+2))^C.
$$

Use disjoint unions for paired actions. Square the domain only in a terminal diagonal test. Stop directly at $s\le d$. On a child recurse only when $v^4\le s^3$. Otherwise the display implies $\log(s+2)=O(r_d)$ by absorbing the logarithm of the logarithm, and then $\log(v+2)=O(r_d)$. The direct calculation costs $2^{O(r_d^3)}$ times a polynomial. The rule is executable without knowing $C$.

Write $L=\log(s_0+2)$ at the root. The sum of log degrees along a descending path is $O(L)$ and its length is $O(1+\log(2+L))$. A node has log branching at most $O(r_d^2+\log(s+2))$. Use

$$
  r_d^2\log(2+L)\le(2r_d^3+\log^3(2+L))/3=O(r_d^3+L).
$$

The equal-share tree bound gives $2^{O(r_d^3)}(s_0+2)^{O(1)}$ visits. Multiply by the maximum local work once. Keep generator lists compressed at each new root, so this polynomial is independent of previous cover sizes. This is the transfer used in both Chapters 12 and 20.

## What to borrow from Lean

These links are for the editors. State every mathematical argument in full in the outline and in the paper. Keep formalization status in [the verification note](verification.tex). The current code remains a record of the quartic theorem.

| Lean source | Argument to take over | Boundary of reuse |
| --- | --- | --- |
| [`quartic_iff_rows`](../Lean-M2/GIModel/Quartic.lean#L24) and [`UniformQuarticGI.normalized`](../Lean-M2/Isomorphism/Quartic/OfCFSG.lean#L50) | Specify one program on words, switch to arbitrary ordered adjacency lists and absorb a front constant once. | Prove the logarithmic estimate separately. Preserve $n+2$ at orders zero and one. |
| [`merge_correct` and `lift_correct`](../Lean-M2/GITheory/Table/Branches.lean#L110) | Prove a single rule for merging successful pieces under ternary closure and for lifting the answer with the entire kernel. Use it in 2·1, 4·2, 5·9 and 7·5. | Ternary closure is a premise to prove for each family. A union of arbitrary cosets can fail it. |
| [`Accept.contained`, `unique` and `transport`](../Lean-M2/GITheory/Abelian/Heavy/Unique.lean#L32) | Every normal subgroup with more than half the mass contains the accepted subgroup. Apply this twice, also after an isomorphism. This isolates the invariance needed in 10·3. | Prove the separation and mass inequalities for the chosen mathematical mass. Require no intertwiner of the chosen coordinate representations. |
| [`outer_gamma` and `position_cap`](../Lean-M2/Isomorphism/First/Quartic/Ordinary/Elementary/External/Terminal/Order/Prices.lean#L29) | For the first proof distinguish the actual position image from the ambient product and derive $2^k\le m$ from the tensor factors. | This count applies to original slots. Recount the letters emitted by the sharp construction. |
| [`partition_bounds`](../Lean-M2/GIReduce/Position/Budget/Volumes.lean#L36) | Partition a run into recursive calls, local tests and combinations before bounding it. | The frame rows require a new count of distinct requests. |
| [`Presentations.Second`](../Lean-M2/GIReduce/Bound/Intersection/TwoPass.lean#L34) and [`Stage.resolve`](../Lean-M2/GIReduce/Bound/Intersection/Filter.lean#L54) | Keep the actual size of the middle object until the second pass. Separate the proposed child from the test deciding whether to recurse. | Replace both the old cutoff and the price of rejected children. |
| [`ofRooted_trace`](../Lean-M2/Isomorphism/Controller/TraceBound.lean#L18) | Count the full trace, input and output words, successful and unsuccessful queries. | Keep the proof of $n(n-\kappa(G))\le n^2$ in [12·1](../Pseudo-Proofs/12_graph/1_main.md#12_graph/1_main::thm::flags). The Lean controller uses a different count, at most $3n^2$. |

## The six-part paper

The reader should meet two different questions in succession. Why can the exponent of the input length be made independent of the degree? How little information about a local symmetry is needed to attain that goal? Part IV answers the first. Part V provides a general tool for subspaces. Part VI answers the second by measuring a matrix position in bits and following its origin in the graph.

Simply appending a stronger corollary would leave the old faithful domains and the old stopping rule in force. A wholesale rewrite of Part V would discard the existing solution to the light subspace problem. Keep that proof in place and give the new argument a part of its own.

| Part | Chapters and scope | Editorial work |
| --- | --- | --- |
| I. The graph problem | 1–3 | Retain the graph, flags and bit model. Rewrite the theorem, comparison, polynomial window and guide to the proof. Draw a direct line from two neighbors that must be matched together to the need for a full coset. |
| II. Groups, algebras and tables | 4–6 | Put compact faithful domains in Chapter 4, arbitrary matrix lists in Chapter 5, and the two kinds of table data in Chapter 6. Include the local-position algorithm needed by Chapter 7. Distinguish a label used to compute an answer from a point in the next faithful action. |
| III. The structure of an intersection | 7–10 | In [Chapter 7](chapters/07-vector-transport.tex) keep the affine chain, tensor decomposition and fourth-power coordinates. Give the elementary implementation and state the cost contract. Move the optimized alternating quotients and source accounting to 17, the moving-position calculation to 19. Keep 8. Revise compact rows in 9 and uniqueness, transport and restoration in 10. |
| IV. A uniform polynomial exponent | 11–12 | Reprice the two passes, prove the one transfer theorem and obtain a complete first witness algorithm with exponent $O(d\log(d+2))$ in base two. End by locating exactly where full local group orders were paid. |
| V. Single-exponential transport | 13–16 | Keep Chapters 13–15 and the radical lifting proof in [16](chapters/16-radical-lifting.tex). Retitle 16 *Radical lifting and common units*. Close with `prop:sharp-span` and the common-unit consequences. Move `sec:main-proof` and `sec:further-questions` to 20. Make clear that the exponential parameter here is the size of a faithful permutation domain. |
| VI. Quasipolynomial dependence on the degree | 17–20 | Prove the sharper ordinary routine and instantiate the transfer once. Complete the proof on graph words, return to the worked example and close the paper. |

### Part VI in detail

| Proposed chapter | Question and proof order | Destination in the outline |
| --- | --- | --- |
| 17. *How much does a simple factor cost?* | Begin with the gap between listing a group and writing one vector. Count all active factors at once. Construct the classical covers, compress the alternating slots and derive the bounds on $W$ and $R$. | 2·5, 3·3, 7·2–7·4 |
| 18. *Small perfect subgroups in linear actions* | Explain why killing an entire matrix position is expensive. Introduce movement and dual marks, prove separation, and obtain the solvable supplement at linear cost in $W$. | 5·5–5·8 |
| 19. *Fixed and moving positions* | Start with the recursion on named positions. Use Chapter 16 on the light positions. Compare the heavy span once, then prove exact recovery at the scalar root. | 5·1–5·4, 5·9, 6·18–6·20 |
| 20. *The dependence on the maximum degree* | Recover vector equality from the projected lines and the two scalar checks. Insert the new price into Chapter 12. Recover the Petersen bijection, the polynomial window and the comparison with unrestricted isomorphism. | 7·5–7·6, 11·4, 12·1 |

Replace the existing question about $2^{o(d)}$ time. The sharper theorem would answer it. Ask whether one can lower the exponent of $\log d$ and which parts of the proof extend to richer inputs. Explain that polynomial dependence on $d$ here would give polynomial time for general graph isomorphism by $d\le n-1$.

### Writing and diagrams

Begin each chapter with a short account of the obstacle left by the preceding chapter. In 17, compare one large permutation action with the smaller amount of data needed to write a vector. In 18, show a shear in a three-dimensional space and draw the moved line beside the annihilator of its fixed plane. In 19, picture one batch containing every heavy position and show where its span and its complementary rows go. In 20, return to the original pair of graphs.

Update the argument diagram with arrows pointing towards the consequences. Adapt [the reply diagram](figures/one-reply.tex) so it depicts three choices of the ordinary routine. Keep the light definition boxes, emphasize the object being defined and use numbered displays for identities reused across chapters. Keep the abstract bound in `equation*`. Use stable equation references for the source estimate, weighted index, local time and transfer. Give every hypothesis at the point where the reader needs it.

The manuscript must be readable independently. Source comments such as `% PP Pseudo-Proofs/7_vectors/4_sources.md#7_vectors/4_sources::thm::cost` can map a proof to its origin. Keep the working record numbers out of the mathematical exposition. Update the preface, reading paths, theorem links, [the master file](main.tex), [the outline](outline.tex), all three appendices, the notation, algorithm and subject indexes, and the verification note. Add a Part V stopping point to the partial builds and include Part VI in the full and outline builds. Check the contents page breaks and the placement of the end matter.

## Writing and review order

| Stage | Deliverable | Condition for moving on |
| --- | --- | --- |
| 1. State the contracts | In a working draft write 1·1, the revised 2·3, the ordinary request, the structural output and the transfer statement. List the actual callers and the hypotheses each supplies. | Each recursive degree has its own bound. The public baseline remains reproducible. |
| 2. Test the hardest local argument | Write 5·5–5·9 first, with the group estimates they need from 2·5 and 3·3. Review the supplement lemma separately. | Check the upper action, solvable kernel, mixed characteristics and the difference between frame images and batch elements. |
| 3. Close the mixed problem | Generalize 5·1 and 5·3, extract 6·19, then write 6·20. | Test all-light, all-heavy, empty, and genuinely mixed cases. Check correlated subgroups and nonscalar complementary algebras. |
| 4. Prove the local price | Complete 7·1–7·6. Retain the elementary proof as a separate specialization. | Verify the two scalar recoveries, source inheritance, the new cutoff and the absolute exponent of $N$. |
| 5. Prove the global price | Complete compact actions in 2·5, 4·2 and 9, restoration in 10, and both passes in 11. Read the entire chain backwards from 12·1. | No use of the graph theorem in the local algorithms. Check actual request counts, denominator kernels, all direct tests and the final bit simulation. |
| 6. Freeze the outline | Review the new estimates independently, then update the file overview, references, and [dependency graph](../Pseudo-Proofs/dependencies.html). | Run structural validation and a separate mathematical read. Every nontrivial dependency has an earlier statement. |
| 7. Write the manuscript | Draft 17–19, then revise 4–12 to supply their interfaces. Revise the end of 16 and write 20. Finish 1–3, the preface, abstract, appendices and indexes last. | Check the proof in reading order without the outline. Rebuild partial and full PDFs, review page breaks, links and figures, and check every theorem against its outline counterpart before release. |

### Evidence to retain during the rewrite

The working export from Pharos has 84 records. Its target is record 69 (`2628beb62d1f9908`). The 69 records in its declared closure omit two supporting arguments. Keep those arguments explicitly in the mathematical dependency chain. Use the following concordance while drafting and record the contribution of the source material accurately when preparing a public version. The archive and automated review verdicts are unnecessary for a reader to check the proof.

| Records in the working export | Use in the new proof |
| --- | --- |
| 6 and **70** | The input can be any matrix list. Use 3·1 at both simple-submodule calls. Avoid assuming a small underlying permutation representation of the matrix group. |
| 33, 35, 43 and **78** | Apply the isomorphism-invariant restoration argument. Prove the split size condition at the caller before invoking restoration. Keep the bound for the direct case separate. |
| 8–9, 38–43 | Quotient operations, compact actions, compatible tables and the two passes. Carry the faithful degrees all the way to 11·4. |
| 2, 12, 14–15, 17, 24–25, 63 | Extract just the group estimates, frames and named-position proof. Omit the separate exterior-power graph applications. |
| 3, 5–6, 10, 37, 66 | Use the public source theorem, short alternating quotients, fourth powers, displacements and listed linear models. |
| 23, 57, 64–65, 67–69 | Check the weighted support calculation and scalar-root assembly. Test the direct all-size count against the two-regime argument. Retain the longer proof in working notes until the new estimates pass review. |

### References and tests

- In [the bibliography](../Pseudo-Proofs/references.md#references::ref::Babai) remove the assertion that an unspecified quasipolynomial exponent alone suffices. Distinguish the arbitrary-group algorithm from [the cubic analysis in Appendix A.2](https://arxiv.org/pdf/1710.04574#page=42). Check its application to the faithful binary strings, the full coset reduction and the bit model.
- Verify the compact action against [Burness, Liebeck and Shalev, Theorem 1](https://www.ma.imperial.ac.uk/~mwl/maxgenfinal.pdf#page=2) and [Ballester-Bolinches, Esteban-Romero and Jiménez-Seral, Theorem A(4)](https://arxiv.org/pdf/2203.16976#page=4). Check the bounded-rank estimate against [Gill, Pyber and Szabó, Proposition 2.3](https://arxiv.org/pdf/1901.09255#page=2). Record the exact hypotheses and exceptions in [Appendix C](appendices/c-external.tex) and [the BibTeX file](references.bib).
- Keep the order-336 example $\mathrm{GL}_3(2)\rtimes\langle\theta\rangle$ with $\theta(g)=g^{-T}$ as a test for 10·3. The natural module and its dual can be exchanged. An isomorphism of the coordinate groups need not preserve a selected irreducible type. Test a nontrivial cover kernel, a diagonal subgroup with surjective projections, a scalar ambiguity in odd characteristic and a fourth power in characteristic two.
- Check the estimates independently for fixed $d$, for $\log d$ of order $(\log n)^{1/3}$, and for $d=n-1$. Verify the empty input and $d=1$ directly. Test every recursion with a stopped child and with a continued child. Trace a successful graph witness and an unsuccessful comparison to the original words.
- The baseline structural check reports 54 files including references and 10,451 formulas with zero errors. Recompute the totals after editing. Check links, namespaces, acyclicity, mathematical hypotheses and the regenerated diagram separately. Keep the public Lean milestones at their proved statements. Change public summaries, page references and the poster only when a reviewed manuscript is ready.
