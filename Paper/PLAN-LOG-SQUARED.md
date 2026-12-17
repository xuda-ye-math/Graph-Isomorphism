# Graph Isomorphism at Bounded Maximum Degree is FPT

## A squared logarithm of the degree and full automorphism groups

16 December 2026 · **Proof outline and manuscript revised** · [Current proof outline](../Pseudo-Proofs/README.md) · [Six-part manuscript](main.tex) · [Previous revision](PLAN-QUASIPOLYNOMIAL.md)

**Scope.** The [revised outline](../Pseudo-Proofs/12_graph/1_main.md#12_graph/1_main::thm::main) gives the squared logarithm and both automorphism groups. It uses both shorter routes in [the coordinate construction](#the-coordinate-construction). The [reading guide](README.md) locates the corresponding theorems and proofs in the [six-part paper](main.pdf). The steps below record the revision plan and its acceptance checks.

Part VI now runs from Chapter 17 to Chapter 24. The first two proofs conclude Chapters 12 and 16, and the last chapter of Part VI proves Theorem 1. The [earlier cubic-logarithm plan](PLAN-QUASIPOLYNOMIAL.md) records the intermediate draft.

[Statement](#statement-and-output) · [Automorphisms](#one-root-per-component) · [Order of work](#order-of-work-in-the-proof-outline) · [Graph recursion](#polynomially-many-recursive-calls) · [Matrix groups](#transport-in-the-defining-characteristic) · [Coordinates](#the-coordinate-construction) · [Paper](#the-six-part-paper) · [Checks](#acceptance-checks)

## Statement and output

Use binary logarithms and keep $r_d=\lceil\log_2(d+2)\rceil$ and $\mathfrak q_d=2^{r_d^2}$. For two simple undirected graphs $G,H$ on $n$ vertices with maximum degree at most $d$, the target for one deterministic program is

$$
        T(n,d)\le C\,2^{a\lceil\log_2(d+2)\rceil^2}(n+2)^b
        \qquad(n,d\ge 0).
$$

The program reads the two graph words. It computes the larger maximum row length $\delta$ (zero for the empty pair) and uses $D=\max(5,\delta)$ internally. Charge all input, working memory accesses and output as before. In [1·1](../Pseudo-Proofs/1_model/1_target.md) use $r_D^2\le 9+r_d^2$. Use absolute integers $C>0$ and $a,b\ge0$.

Only the main theorem in each presentation should also give the equivalent form for $n\ge 2$, $d\ge 1$,

$$
             T(n,d)\le d^{a'\lceil\log_2 d\rceil}n^{b'}
                      =d^{O(\log_2 d)}n^{O(1)} .
$$

For $d\ge2$ use $2^{(\log_2 d)^2}=d^{\log_2 d}$. At $d=1$ the degree factor in the second display is one and the remaining constant is absorbed by the power of $n$. Keep shifted quantities in the abstract, auxiliary results and corollaries.

**Proposed output convention.** Return generators of both $\operatorname{Aut}(G)$ and $\operatorname{Aut}(H)$ on every valid input, including a negative comparison. Return the decision bit and, on success, one vertex bijection $\sigma:G\to H$. Under the existing right action convention this describes every isomorphism,

$$
  \operatorname{Iso}(G,H)
     =\operatorname{Aut}(G)\sigma
     =\sigma\operatorname{Aut}(H),\qquad
  \operatorname{Aut}(H)=\sigma^{-1}\operatorname{Aut}(G)\sigma.
$$

On failure the isomorphism set is empty. A single graph can be paired with itself. The output represents the groups by generators. It requires neither an enumeration of the graph automorphisms nor a canonical labeling.

Keep the current decision bit and optional witness as the first fields. Append two length-prefixed lists of image vectors, in source then target order. Each list has at most $(n+1)^2$ generators after [sifting](../Pseudo-Proofs/2_groups/1_presentations.md#2_groups/1_presentations::lem::sift). The unary output has length $O((n+2)^4)$. Require exact parsing of the new word. With empty lists for the trivial groups, the order-zero answer is `1000`. The former witness format is a projection of this output. Update [1·2](../Pseudo-Proofs/1_model/2_machine.md) and [2·1](../Pseudo-Proofs/2_groups/1_presentations.md) wherever realization, size or relabeling depends on the answer. Run the final machine simulation once.

## One root per component

Allow the two trial components to come from either input, including two copies of the same component. Keep the [flag extension](../Pseudo-Proofs/12_graph/1_main.md#12_graph/1_main::lem::extension) and its two disjoint rooted copies. The final layer already returns generators of the entire group preserving the root pair as a set. Use this information before discarding a rooted trial.

1. **Root stabilizer.** Compare two copies of a connected graph $C$ with the same chosen root $x$. In the final group compute the pointwise stabilizer of the two roots by an orbit and stabilizer computation. Only then restrict its generators to the first copy. The image is $\operatorname{Aut}(C)_x$. Every element of this stabilizer extends by the identity on the other copy. Simply discarding root-swapping generators could lose products that fix both roots.
2. **The orbit of the root.** For every $y\in C$, try the roots $x,y$ on the two copies. A successful swap restricts to a map $g_y$ with $x^{g_y}=y$. Take $g_x=1$. For every $\alpha\in\operatorname{Aut}(C)$ the product $\alpha g_{x^\alpha}^{-1}$ fixes $x$. These representatives and the root stabilizer therefore generate the full connected group. A path of length at least two tests that the algorithm accepts only the reachable target roots.
3. **Types in the two graphs.** Process the components of the disjoint union in vertex order, keeping track of the side. Pick one unclassified representative $C$ at a time. Compare its fixed root with roots of every remaining component of the same size. Store one map $\tau_i:C\to C_i$ for each successful match, including the identity on $C$. Run all self trials in step 2 during this scan. Keep every component in its own graph for the output.
4. **The two automorphism groups.** Work separately on each side. In copy $C_i$ use $\tau_i^{-1}a\tau_i$ for the representative generators $a$, extending by the identity elsewhere. Exchange successive copies of the same type using $\tau_i^{-1}\tau_j$ in one direction and its inverse in the other. The internal generators give the full kernel on the set of components. The exchanges generate the full symmetric image on each type. This proves equality of the generated group with the whole automorphism group. Isolated vertices give exactly a symmetric group.
5. **The comparison.** Test equality of type multiplicities across the two sides. If they agree, pair copies in the stored order and take the union of the maps $\tau_i^{-1}\tau_j$. A discrepancy forces a negative answer. Finish the group computation even after finding a discrepancy.

Reuse the self trial at $y=x$ for the pointwise stabilizer. For a representative $C$ there are at most $2n$ target roots, including its own. One trial takes at most $|C|-1$ string stabilizations. If $\mathcal R$ is the set of representatives, the combined count is

$$
       \sum_{C\in\mathcal R}2n(|C|-1)
       \le 2n\bigl(2n-\kappa(G)-\kappa(H)\bigr)\le 4n^2 .
$$

Here $\kappa$ counts components, including isolates. The sum of $|C|-1$ over all components on both sides bounds the sum over representatives. Replace the greedy witness comparison by this single scan. Its $4n^2$ bound includes the self trials. Keep the proof in [12·1](../Pseudo-Proofs/12_graph/1_main.md) and [Chapter 3](chapters/03-graph-reduction.tex). Retain the anchors for the graph transfer and main theorem. The class $\widehat\Gamma_D$ is required of the rooted layer groups. The completed graph group can contain a symmetric group on arbitrarily many equal components. It never becomes an input to the bounded-degree recursion.

## Order of work in the proof outline

Keep `1_model` through `12_graph`, the chapter and file IDs in the form 5·8, semantic anchors, and arrows from prerequisites to results. New file numbers below are proposed allocations. Keep existing incoming links wherever a statement retains its role. A proposed stronger lemma can be developed beside its predecessor until its proof is checked.

| Order | Files | Deliverable before moving on |
| --- | --- | --- |
| 1 | 1·1–2, 2·1, 12·1 | A parameter-independent graph reduction returning both groups, with the new word, right actions and call count. Check it first with the existing time bounds. |
| 2 | 2·1, 2·3, 2·5, 3·3, 4·1–4 | A table theorem with polynomially many calls, short wreath products with the correct top group, and an explicit small-domain string bound. |
| 3 | New 3·4, 7·1, 7·5–6, 9·1–4, 10·1–3, 11·1–4, 12·1 | A single transfer theorem. Reprove the first two bounds with the stronger output. Leave the last local estimate open at this stage. |
| 4 | 3·1–3, 5·5–8, revised 5·9 and new 5·10–11 | Exact subgroup and kernel operations, movement estimates, short tests and a dimension budget that survives repeated group changes. |
| 5 | Proposed 5·12–16 | Prove the transport theorem for named matrix groups. Check the passive case and the nonconstant number of active changes separately. |
| 6 | New 3·5–8, 6·19–20, 7·3–5 | Rational dual coordinates, one scalar comparison and the final ordinary vector bound. The family-specific lemmas can be verified independently of steps 4–5. |
| 7 | 12·1, references, outline overview and interactive graph | Substitute the last estimate, check the three results and their output, and audit the whole dependency graph. Start paper editing after this point. |

The new proof has two independent numerical obligations. A fast local computation can still generate too many recursive calls. Conversely a polynomial number of calls cannot pay for a cubic exponent inside a single call. The two branches meet in the final substitution. An arrow below points to the result it helps prove.

```mermaid
flowchart BT
    G["Flags and component groups"] --> T["Graph transfer"]
    C["Small steps in a coset tree"] --> Q["Polynomial table count"]
    Q --> R["Two structural reductions"]
    S["Small-domain strings"] --> R
    R --> T
    M["Movement and kernel estimates"] --> F["Comparisons on named positions"]
    F --> L["Heavy and light positions"]
    L --> V["Ordinary vector transport"]
    A["Rational dual coordinates"] --> V
    V --> H["Theorem 1 with both groups"]
    T --> H
```

## Polynomially many recursive calls

### State the common transfer first

In [2·3](../Pseudo-Proofs/2_groups/3_services.md) distinguish the size of a faithful domain from the length of the data attached to it. Write $N\ge16$ for the explicit input measure, including the field characteristic by value where required. In one structural reduction let $b_0\ge16$ bound $d$ and the initial degrees of the permutation covers. A later record may be much longer than $b_0$.

Use one local exponent $\mathsf F(d)$ with $r_d^2=O(\mathsf F(d))$. Specify a bound for each of the following operations separately.

| Operation | Quantity that may determine later calls | Work or record bound |
| --- | --- | --- |
| Full string transport on $z$ positions | Use directly only at $z\le(d+2+\log N)^{O(1)}$ or at a proved stopping case | $2^{O(\mathsf F(d))}N^{O(1)}$ on those domains |
| Sourced, simple, genuine prime-field transport in dimension $u$ | $(u+2)^{O(1)}$ compatible tables in the original sections, each with $(u+2)^{O(1)}$ rows | $2^{O(\mathsf F(d))}N^{O(1)}$ local work and $(\mathfrak q_d N)^{O(1)}$ bits per table |
| Compatible table on $m$ rows | $(d+m+2)^{O(1)}$ short intersection requests | $(\mathfrak q_d N)^{O(1)}$ local work and bits per request |
| One structural reduction with compact input | $b_0^{O(1)}$ external requests | $(\mathfrak q_d b_0)^{O(1)}$ bits per record, plus the allowed local work |
| Two reductions at faithful degree $s>d$ | $(s+2)^{O(1)}$ candidate faithful calls | Retain all lifting data at the parent |

Ordinary calls end at compatible tables, and the table algorithm ends at short intersections. Compose the two counts explicitly. In [7·5](../Pseudo-Proofs/7_vectors/5_entries.md) state the ordinary theorem at the table interface and derive its short-request version by one substitution. Supply a permutation source for every ordinary call, including calls inside the small cyclic calculation. Keep the cover denominator arbitrary.

For $\mathsf F(d)=d\log(d+2)$ and $d$, the existing Babai–Helfgott string estimate suffices. For $\mathsf F(d)=r_d^2$ use [Hajiaghayi–JafariRaviz, version 2, Proposition 7.2](https://arxiv.org/pdf/2611.01399v2#page=24). It supplies the full string answer for a generator-given group at cost $2^{O(\log^2(z+2))}$ times a fixed polynomial in the input. Lift through the position kernel. Even a diagonal test on the square of a small domain stays within budget because $\log^2(2+\log N)=O(1+\log N)$. State explicitly where this preprint is used. Retain the earlier string bound for the first two proofs. Applying it to the revised final algorithm would give the cubic logarithm again. Preserve the unrelated cubic point test of [2·2](../Pseudo-Proofs/2_groups/2_sections.md#2_groups/2_sections::thm::cubic).

### Replace the listed simple group merge

- **2·3.** Permit $(R\times Z)\wr W$ with $W\le S_q$ in $\widehat\Gamma_d$, $q\le(d+2)^{O(1)}$ and $\deg Z\le(d+2+\log N)^{O(1)}$. Keep the $S_q$ construction for $q\le d$. For a larger star, use its actual listed row image $W$. In that image find a permutation sending all source components of the nonempty-entry graph to their prescribed targets, and the subgroup fixing the source components setwise. Enumerate this image locally. With the independent pivot subgroups from the current `lem::one`, one diagonal intersection suffices. Prove the paired projection lemma with the same outer permutation in both projections.
- **3·3 and proposed 4·3.** From [the classical models](../Pseudo-Proofs/3_algebra/3_models.md), prove a chain lemma for a listed simple $T$ outside the natural alternating case. For $V\le T$ of index $\ell$, construct a chain from $T$ to $B\le V$ with steps of index $\mu(T)^{O(1)}$ and $[T:B]\le\ell^{O(1)}$. Here $\mu(T)$ is the least proper subgroup index. Give the table algorithm. Separate bounded rank, invariant spaces and their duals, forms, and the even-characteristic symplectic passage to an orthogonal group. For large irreducible maximal subgroups record exactly the cases used from [Alavi–Burness, Section 4.2](https://arxiv.org/pdf/1311.6733v2), including Propositions 4.7, 4.17, 4.22, 4.23 and Corollary 4.31. If $H_0,U\le M\le G$, charge the descent to $U$ by $[G:M]^{O(1)}$ and use $[U:U\cap H_0]\le[M:H_0]$ for the remaining index. Check termination when dimension stays constant.
- **4·1–2 and proposed 4·4.** Keep the primitive series, abelian visits and natural alternating merge of [4·2](../Pseudo-Proofs/4_tables/2_wreath.md). For the listed branch with $T^k$ acting transitively on $t$ children, delete trivial factors and prove $2^k\le t$. Store the orbits of all subproducts, at most $2^kt\le t^2$ nodes. Match factor tags by subset pairs at cost $4^k$ times a polynomial. At a fixed tag the induced group on $\ell>1$ rows contains a transitive normal $T$ of index at most $3\ell\log\mu(T)$. Restrict to its cosets and keep the pointwise kernel. Lift the rows to the leaves of the chain for a point stabilizer. Impose both the original row constraint and the leaf arrow. Process each pair of tree nodes once, with one restricted wreath intersection per aligned star. Project back before starting the next star.
- **Check the count.** Prove ternary compatibility under shared descendants and exact recovery by the surjective leaf map. An enumeration of $|T|^{O(1)}$ possibilities is local. It must produce a compressed answer before another request is made. Keep the general sparse-label procedures where they are used internally. Keep the auxiliary lemmas in 4·2. Move the final `thm::tables` to 4·4, importing 4·2 and 4·3. Update each incoming link, including the source comments when revising the paper.

### Keep the dimensions and the number of calls small

1. In [7·1](../Pseudo-Proofs/7_vectors/1_slots.md) and 7·5 count actual split nodes, pairs of summands and coordinate rows in terms of the original prime dimension $u$. Do this before factoring in the cost of writing an entry. Every internal coordinate algorithm returns a single compressed answer on its original cover.
2. In [7·6](../Pseudo-Proofs/7_vectors/6_affine.md) retain the translation correction, fixed point test and `lem::local_affine`. Use the shared 3·4 facts. In the nonprincipal case write $V=\bigoplus_i V_i$ with $V_i=[V,T_i]$. The affine action on each summand factors through the actual conjugation image. Enumerate a listed image **inside** one summand comparison. Use the displacement argument on three-cycles only for natural alternating factors. Use a table of summand transitions with at most $u$ rows, and at most $2\binom d3$ cycle rows per natural comparison. Prove the component cocycles compose and include the centralizer in each pullback. A separate ordinary call for every conjugate in a listed factor could cost a power of $\mathfrak q_d$.
3. In [9·1–4](../Pseudo-Proofs/9_structure/1_matching.md), [10·1–3](../Pseudo-Proofs/10_abelian/1_equations.md) and [11·1–2](../Pseudo-Proofs/11_bounds/1_tasks.md), retain the mass, height and fourth-power estimates. Count actual alignment rounds, row pairs, linked proposals, equation summands and zero-kernel jobs. Show that a local reset uses compact $Y(T)$ domains and that grouping $h$ domains reduces the corresponding charge by the required factor. Bound the current cover degrees, dimensions and source degrees by $b_0^{O(1)}$. A list of automorphisms cannot index external calls.
4. For top $Q$ and largest kernel log order $M$, retain $\log |J|\le\log|Q|+M+(d+2+\log b_0)^{O(1)}$ and $\deg B\le(1+M)(d+2+\log b_0)^{O(1)}$ in [11·2](../Pseudo-Proofs/11_bounds/2_reduction.md). The dependence on $1+M$ must be linear. For trivial top, exhibit the cyclic normal subgroup of $J$.
5. In [11·3](../Pseudo-Proofs/11_bounds/3_small.md) perform the $J\wr W$ comparison locally. Redo each degree calculation with $q\le(d+2)^{O(1)}$, including $qd$ for cyclic layers. Keep the two-copy source, the faithful irreducible solver and both projection kernels. Check that this solver uses only group operations and small string tests to answer its own short requests. It must never reenter the main recurrence. The remaining paired diagonal on $(B\times Z)\wr W$ needs at most $2q(\deg B+\deg Z+1)$ faithful points.

### Close the recurrence

In [11·4](../Pseudo-Proofs/11_bounds/4_intersection.md) make both substitutions on covers of degree polynomial in $d+s$. The first cuts orbits at $\sqrt s$, the second takes the whole first ambient group as one kernel factor over the trivial top. Bound the first log order and then the new faithful degree by

$$
             v\le(d+2)^C\sqrt{s}\,(1+\log(s+2))^C .
$$

Use fresh compressed arrays on every continuing edge. Solve directly at $s\le d$. For $s>d$ recurse only if $v^4\le s^3$. Failure implies $\log(s+2)=O(r_d)$ and then $\log(v+2)=O(r_d)$. Prove the degree bound and the candidate count separately. Only the second uses the sharpened table and affine estimates.

Along every path the internal $\log s_i$ shrink by a factor at most $3/4$. With polynomial branching the sum of the logarithms of the child counts is $O(\log(s_0+2))$. The tree therefore has polynomially many occurrences, including adaptive calls. Sum the local cost over these occurrences. In particular no term $r_d^2\log(2+\log(s_0+2))$ remains. Return to arbitrary quotients by one initial reduction, and then to flags by one table per layer. The resulting graph transfer costs $2^{O(\mathsf F(D))}(n+2)^{O(1)}$.

**First checkpoint.** Substitute the existing enumeration and single-exponential subspace algorithms and recover the two earlier bounds with full output. Check that neither application uses the improved string exponent.

## Transport in the defining characteristic

### The theorem needed at the end of Chapter 5 of the outline

Give a solvable permutation group $P$, listed matrix groups $G_i\le\operatorname{GL}_{a_i}(q_i)$ with individually named positions, and an arbitrary subgroup $H\le P\times\prod_iG_i$. Assume the $q_i$ and the coefficient field $F$ have characteristic $p$. Only $H$ has to act projectively on the given space $V$. A unital algebra $C$ commutes with its lifts. Put

$$
  w_i=a_i\lceil\log q_i\rceil,\quad W=\sum_iw_i,\quad
  \mathfrak r=\max\bigl(\{3,\lceil\log(s+2)\rceil\}\cup\{w_i:1\le i\le s\}\bigr),
$$

where $s$ counts the named positions. Reserve $r_d$ for the degree of the original graphs. The required local result is a full transporter for $xC\mapsto yC$, with a correcting unit for a successful representative, in

$$
                 2^{O(W+\mathfrak r^2)}N^{O(1)}.
$$

Derive full ordinary subspace transport by stacking two rank-$k$ bases on $k$ copies. This already returns a full coset. The scalar calculation can call it directly, without a further reduction from decision to search.

### Components of the proof

| Outline module | Main statement to establish |
| --- | --- |
| 3·4, shared affine facts | Move the affine arguments independent of the permutation source out of 7·6. This earlier module must not import Chapters 5–7. Show that a faithful simple nonprincipal affine image in the listed-product problem factors through one listed coordinate, using the unique minimal normal subgroup and the projection kernels. Keep the cost of a scan internal. |
| 5·5, frames | Separate fixed names from moving positions. Prove separation by primal and dual vectors. For fixed names the extra test uses at most fourteen vectors in one slot, or the empty test. The simple quotient to detect must be nonabelian. Explain why perfection supplies that condition. |
| 5·6, components | Strengthen the simultaneous-quotient estimate for irreducible $L\le\operatorname{GL}_n(q)$ mapping onto $T_1\times\cdots\times T_k$ to $2^{c k}\max_j\log\mu(T_j)\le Cn\log q$. Retain the field factor and allow an arbitrary kernel. Record which structural bounds are existential and which subgroups must actually be constructed. |
| 5·7, movement | Choose perfect lifts $Y_j$ in the separate quotient coordinates simultaneously, independently of the modules. With $\operatorname{mov}_V(Y)=\dim[V,Y]+\operatorname{codim} V^Y$, prove the uniform sum bound below through arbitrary filtrations. Supply the alternating-block estimate needed for permuted positions. |
| 5·8, supplements | Prove the index bound on the moving positions by passing to induced modules over position orbits. Count both the kernel on positions and the action moving them. Construct the normal join and a supplement meeting it in a nilpotent group. Separate this use from the construction at fixed names where the passive image need not be solvable. |
| 5·9, named comparisons | Replace the old cubic enumeration theorem. Define the actual-subgroup input, the elementary coset operations in a solvable group times listed groups, the correcting units and the dimension budget. Reuse the algebra lemmas already established for a fixed group. |
| 5·10, kernels | Pass through a normal $p$-subgroup and a remaining central kernel, with a bound on the sum of prime dimensions. |
| 5·11, comparisons on one batch | Define the two projection kernels and the subgroup on which the lifts commute. Resolve row algebras, radical layers, center identifications and section differences. Prove the squared-dimension estimate before assembling the row answers. |
| 5·12, the tree for fixed names | Bound the depth, row count and local enumeration separately. Prove that the relaxed conditions lose only a normal join fixing the source. Return a single residual comparison and all lifts at each node. |
| 5·13, a change of groups | In the matching characteristic construct the new product after removing a normal $p$-group. Explain exactly how the action is pulled to a fiber product and becomes an ordinary comparison on the new product. This is needed for the fixed number of changes in 5·14. |
| 5·14, small remaining sections | Prove the passive terminal algorithm with eight changes, retaining the actual batch mass in its cost. |
| 5·15, two representations | Separate the large and small simple sections. Keep disjoint inherited dimensions for the width bound and a second representation for the movement bound. Prove contraction, index and central-kernel bounds at the same time. |
| 5·16, iteration | Close the sum over a nonconstant number of group changes. Bound the size of the data at every node in the original parameters. Return the entire coset, unit and subspace corollary. |

Use [Halasi–Liebeck–Maróti, Proposition 5.9](https://arxiv.org/pdf/1802.06972v1#page=16) and [Burness–Seress, Theorem 2.5](https://arxiv.org/pdf/1309.5584v2#page=5) as inputs to the short-test proof. Supply the intervening argument for arbitrary linear images. For 5·6–8 the common target is

$$
       \sum_j(\log|T_j|)\operatorname{mov}_V(Y_j)
                  \le C(\dim V)^2\log q .
$$

Use the existing notation $\beta$ for the product of orders of nonabelian composition factors. For the scalar call it suffices to treat equal prices on positions. For a group $S$ on the moving positions, if $K$ contains all perfect subgroups of induced movement at most $4\mathfrak r$, prove

$$
 \log\beta(S/K)
 \le C\sum_i n_i+\frac C{\mathfrak r}
             \sum_i n_i\bigl(n_i\log Q_i+\log |i^S|\bigr)=O(W).
$$

Give the argument for the moving quotient explicitly. Using the estimate on the kernel of the position action alone leaves a possible factorial loss.

### Four calculations that must appear in full

**1. Dimension after restriction and passage to an image.** Measure a cyclic comparison by $m=[F:\mathbb F_p]\dim_F V$ and a subspace comparison by its rank times the prime dimension. For a subspace split at dimension $\ell$ verify, with projection and intersection ranks $k_1,k_2$,

$$
 k_1(n-\ell)+k_2\ell+k_1(\ell-k_2)\le(k_1+k_2)n .
$$

For a $z$ by $e$ matrix block with $k$ variable columns of rank $j$, charge $zj+(z-j)(e-k)\le ze$. Keep the affine case over $\mathbb F_2$. Explain what happens to a correcting unit, a subgroup kernel and a projective scalar at each restriction. In passing to an image, remove the normal $p$-group on irreducible pieces. For a remaining central kernel of order at most $M$, kill scalar commutators at index at most $M$ and split the relevant eigenvalues over an extension of degree at most $M^2$. Show that the total outgoing prime dimension is at most $M^3m$, including all translates. A central subgroup need not have scalar lifts initially. In an affine branch returning to the prime field, use the endomorphism field and recover the actual scalar.

**2. Calls caused by one batch.** Write $K_B$ for the kernel on all positions outside the batch, including the passive part, and $D_B$ for the kernel on the batch. Let $D_B^0$ consist of those elements of $D_B$ whose lifts commute literally with the $K_B$ lifts. Prove normality and the injection $D_B/D_B^0\hookrightarrow\operatorname{Hom}(K_B,F^\times)$. Write $b_i$ for the logarithm of the maximum order of an element of $G_i$. For each ordered pair of rows prove

$$
        \sum_{\rm children}m_{\rm child}^2
                  \le C\,2^{2\sum_{i\in B} b_i}m^2 .
$$

The field identifications for one pair of blocks form a coset of a cyclic group. Its size is bounded by a maximum element order in $H/D_B^0$. Bound the squared charge for one pair of compatible blocks by the product of their dimensions. Prove the analogous bound for the affine section comparison using evaluation on a cyclic generator. Store the answers for each block pair and center identification before scanning the remaining quotient. Never start a fresh recursive comparison for each quotient element.

**3. The two kinds of terminal calculation.** Throughout a frame tree use the active log mass $A=\sum_i(1+\lceil\log |G_i|\rceil)$, maximum summand $e$, row parameter $v=\mathfrak r_0(t+1)$ with $\mathfrak r_0=O(\mathfrak r)$, and

$$
         M_0=\max(1,2e,\lceil\sqrt{Av}\rceil).
$$

Choose a seed of mass between $M_0/2$ and $M_0$ when the remaining mass exceeds $M_0$. The depth is at most $2A/M_0$, the local batch mass at most $M_0+4te$, and the log of the row multiplicity at one node $O(v)$. Small-mass leaves enumerate their active image and pass to the passive kernel. Residual comparisons after separation require a different argument.

For the passive solver use the threshold $B_{\star}=\lceil\mathfrak r^{7/4}\rceil$ on the log order of every nonabelian simple section. The passive slots also require $\log|G_i|=O(\mathfrak r^{7/8}w_i)$. Set $t=\lceil\mathfrak r^{1/8}\rceil$. Check $A=O(\mathfrak r^{7/8}W)$, $e=O(\mathfrak r^{15/8})$ and $v=O(\mathfrak r^{9/8})$. Then $te=O(\mathfrak r^2)$ and $\sqrt{Av}=O(\mathfrak r\sqrt W)$. Prove the inherited section bounds after each change and $(C/t)^8\mathfrak rW=O(W)$. The first change must work for an action on a subgroup only. Explain why the following seven can use whole products. Keep $4te$ until these substitutions have been made.

**4. Repeated changes for the large factors.** For simple factors of log order above $B_{\star}$, verify the classification and defining-characteristic cutoffs, including the index in [Collins, Theorem A](https://arxiv.org/pdf/0709.3245#page=2) and its range of dimensions. Establish the lower bound $\Omega(\mathfrak r^{3/4})$ on an active absolute constituent. Two such factors cannot both act nontrivially on a single irreducible tensor constituent of dimension at most $\mathfrak r$ for sufficiently large $\mathfrak r$. Handle bounded $\mathfrak r$ by direct enumeration. Count repeated and diagonal factors once where the projection identifies them. Construct the small image, prove that its kernel still reaches the full large product, and apply the simultaneous movement estimate to that kernel.

Let $W_c$ include all inherited active widths and all accumulated passive widths. It never increases. At each change bound the logarithms of the index and the remaining central kernel by $O(W/\sqrt{\mathfrak r})$. The second representation measures $U=\sum_{\rm active} n_i^2\log Q_i$. With fixed sufficiently large $t$ prove $U_j\le2^{-j}\mathfrak rW$ at level $j$. Use node weight $m^2 2^{cW_c}$, since $b_i=O(w_i)$ and removing a batch pays for its center identifications. For $k=\lceil\log\mathfrak r\rceil$ the log of the total growth is

$$
  O\left(k\mathfrak r+
       \mathfrak r\sqrt W\sum_{j<k}2^{-j/2}
       +\frac{kW}{\sqrt{\mathfrak r}}\right)
  =O(W+\mathfrak r^2).
$$

Stop with $U_k\le W$. Rebuild the matrices and compressed arrays on their own domains at each call. Keep parent representatives at the parent. Check separately that neither the repeated field changes nor a polynomial in the previous record length raises the input polynomial to a power depending on $k$.

**Second checkpoint.** Verify the four calculations with arbitrary subgroup correlations, nonscalar coefficients and both zero and nonzero kernels. Do this before importing the final theorem in 6·20.

## The coordinate construction

The original [7·3](../Pseudo-Proofs/7_vectors/3_coordinates.md) already makes a jointly injective map from a fourth tensor power to a direct sum of coordinates. Each coordinate map is onto. Its arrow is induced by the **genuine** fourth tensor action. This is the natural place to separate the defining characteristic of a simple group from the characteristic $p$ of the module being compared.

### The rational line families

Use the existing large classical models and consistent identifications within each type. In proposed 3·5–8 prove the following statements for a projectively faithful, absolutely irreducible inner action on a space $X$ of dimension $h$ in characteristic different from the defining characteristic. Construct invariant families of rational lines spanning the indicated dual tensor power. Bound the number of lines by $(h+2)^C$ with an absolute $C$. The time may be polynomial in the group list and explicit matrix input.

| Simple type | Tensor power of $X^*$ | Point to justify |
| --- | ---: | --- |
| Projective special linear | 1 | Construct a rational fixed vector with polynomial orbit and prove spanning by irreducibility. |
| Projective unitary for all fields, and symplectic for even fields | 2 | Prove an actual surjection onto the dual square and recover rational fixed spaces. |
| Symplectic in odd defining characteristic | 4 | Treat the fourth power, including the small-rank cases and the required lifts. |
| Projective orthogonal | 1 | Check both signs, the polar form and the odd-dimensional convention in characteristic two. |

Allow the module characteristic to divide the group order. A composition factor in a permutation module does not by itself give a surjection. Record the direction of each embedding and dual map, the descent of fixed spaces by linear equations, and the cost of constructing the families. Use [Nguyen on Schur covers of classical groups](https://arxiv.org/pdf/1108.2896v1) to locate the covering statements and check the rank exceptions and the specific covering maps. Distinguish this use from the inspiration for the parabolic arguments in [Guralnick–Larsen–Tiep, proofs of Theorems 3.5 and 3.6](https://arxiv.org/pdf/1904.08070v2#page=8). Supply the modular argument explicitly. Small groups with $\log|T|=O(\log\mu(T))$ can instead be treated by the present index estimate.

### Shorter route A — use the same coordinate table

Test this version before introducing a separate recursion on partial contractions.

1. In the last instantiation only, take fourth products of the degree-one families and pairs of the degree-two families. For each line in the resulting fourth dual choose a nonzero functional, using its kernel as the label data. Pull the family across equivalent slots. Prove invariance under the full induced $J\le\operatorname{Aut}(T)$, including the outer arrows. The family may consist of several orbits.
2. Tensor these maps with the existing abelian and alternating projections. Because $\prod h_i\le m$, $h_i\ge2$ and the number of slots is at most $\log m$, the extra factor $\prod_i(h_i+2)^C$ is polynomial in $m$. Prove the new bound $m^{O(1)}$ for all labels and ordered pairs. Keep the earlier numerical $m^{132}$ count only for the original label family. Include all zero coordinates.
3. Prove joint injectivity, surjectivity of each projection and transport of its kernel. At a fixed label the new one-dimensional tensor outputs contribute a single scalar, even when the factors are permuted. Hence the **projective** action on the remaining coordinate factors through the residual slot image. Show this by writing the tensor permutation and the local maps. Retain the actual subgroup, all correlations and the kernel of its projection to that image.
4. In the genuine action keep the induced arrows $D_{\alpha,g}$ characterized by $\pi_\alpha D_{\alpha,g}=\rho(g)^{\otimes4}\pi_{\alpha^g}$ in right-action notation. Prove that the arrows compose. After the residual line comparison pull back to the entire label stabilizer, then impose vector equality with $D_{\alpha,g}$. One common variable has to match every coordinate. After matching fourth powers, apply the second scalar test on the original vectors. Check characteristic two and nontrivial fourth roots of unity explicitly.

**Fallback.** If the enlarged table complicates the residual action, keep the same invariant line families but perform partial contractions inside each old table entry. Align actual local arrows, compare the surviving tensor lines, impose their multiplier ratios against one nonzero reference contraction, and restore the actual subgroup. Bound this work by $(\mathfrak q_d N)^{O(1)}$ locally. It must not increase the number of external rows or tables.

### Shorter route B — use one size bound at every dimension

Use the current inner-group restriction for the remaining large classical slots, which now have defining characteristic $p$. Pay the outer indices by the [source estimate in 7·4](../Pseudo-Proofs/7_vectors/4_sources.md). Pull back along the listed scalar-kernel covers already constructed in 3·3. Keep slot permutations within types and lift all kernels. If this restriction cannot be made at the stated price, construct a listed prime-field cover of the full almost simple image instead and charge its width by $O(\log\mu(T))$. Use the same identification on every copy of a type.

This third construction starts from the original slot data. Leave the cutoff in `prop::initial` unchanged for the first two proofs. For the third instantiation alone, let $m$ be the homogeneous dimension before tensoring and take

$$
 u_{\star}=\max(64,129\lceil\log(m+2)\rceil),\qquad
 \lambda_{\star}=\lceil\log(u_{\star}+2)\rceil .
$$

Use $u_{\star}$ as an upper bound on the number of positions. A compressed alternating slot with union size $s_i$ uses a binary model on $s_i+2$ points only if $s_i+2<\lambda_{\star}$. Otherwise fix the slot individually and use the alternating groups on its large atoms. If there are $\ell$ fixed slots, $\ell(\lambda_{\star}-2)\le128\log m$ and $\ell\le\log m$, so $\log(\ell!)=O(\log m)$. Check the parity and small atoms just as in the first restriction. All binary permutation models for the alternating positions are now light, even if $p$ is odd.

Adapt [6·20](../Pseudo-Proofs/6_auxiliary/20_scalar.md) to the supplied upper bound $u_{\star}$. Define light by $w_i<\lambda_{\star}$, set $\mathfrak r\ge\lambda_{\star}$ and retain the cost of $u_{\star}$ explicitly. [6·19](../Pseudo-Proofs/6_auxiliary/19_light.md) already accepts an upper bound on the number of positions. It costs $2^{O(\omega+u_{\star})}N^{O(1)}$ for the light complement. Verify that $\omega=O(W)$ and prove

$$
 \log[A_\alpha:A_\alpha^1]+W+u_{\star}+\mathfrak r^2
             =O\bigl(\log(a+2)+\log(m+2)+r_d^2\bigr)
             =O(r_d^2+\log N),
$$

where $a$ bounds the original source degree and $A_\alpha^1$ is the actual restricted image at a label. Use the sum of $\log\mu(T_i)$ on the original slots, before passing to the fourth tensor power. Use $\mathfrak r=O(r_d+\log(2+\log(m+2)))$. This estimate would remove the need for a large-input branch. If the exact position count is required by the implementation, pad with $O(\log(m+2))$ trivial binary slots, fix them in the actual group and check projection in both directions. Keep the case $m=1$ direct.

### Close the scalar comparison

Name all heavy positions at log index at most $W$. Use one layer of batches, each containing all the heavy positions and at most $12\mathfrak r$ light positions. Include every admissible padding set. Cover the moved positions by regular marks with sum of local dimensions at most $8\mathfrak r$ and use at most $4\mathfrak r$ further primal or dual objects. Verify the additional position and fiber tests. The log cost of the light padding is $O(\mathfrak r\lambda_{\star}^2)=O(\mathfrak r^2+u_{\star})$. For each padding choice compare spans under the independent full heavy product by 5·16. Only those slots require a common characteristic. The actual subgroup restrictions return in the row tables. The complementary comparisons use only light positions, possibly with nonscalar coefficient algebras. Prove the movement bound for the final solvable calculation and restore every translate.

**Third checkpoint.** In 7·5 finish an exact coordinate entry with no external calls. Check the number of external tables against the original dimension again. Insert $\mathsf F(d)=r_d^2$ in the transfer and update `thm::main` and `cor::window` in 12·1. Only now update the outline overview and [interactive proof](../Pseudo-Proofs/dependencies.html).

## The six-part paper

### Why rewrite Part VI

In the preceding draft, Chapter 19 paid a cubic exponent for scanning a named batch, and Chapter 20 asked how to reduce this cost and the repeated request count. A seventh part would have asked readers to learn two versions of the same transport problem. The new [Chapter 17](chapters/17-simple-factors.tex) opens with the cost of listing a product of matrix groups. [Chapters 19](chapters/19-cyclic-spaces.tex) and [20](chapters/20-batches.tex) develop the new batch calculation, and [Chapter 24](chapters/24-degree.tex) completes the proof.

### A single main theorem and a three-stage table

Reserve **Theorem 1** for `thm:main`. In [Chapter 1](chapters/01-introduction.tex), replace the two preliminary theorem statements with one short table immediately after the main result. All three rows give a witness on success and generators of both automorphism groups on either outcome. Use the padded bounds in the table. Give the equivalent unpadded form only in Theorem 1.

| What changes | Worst-case bit cost | Statement and proof |
| --- | --- | --- |
| Enumerate the allowed permutations of a batch. | $2^{O(d\log(d+2))}(n+2)^{O(1)}$ | [Chapter 12](chapters/12-intersection.tex), `thm:first-fpt` |
| Compare the span of a batch up to a unit. | $2^{O(d)}(n+2)^{O(1)}$ | [Chapter 16](chapters/16-radical-lifting.tex), `thm:linear` |
| Refine the coordinates and reduce the groups acting on the remaining positions. | $2^{O(\log^2(d+2))}(n+2)^{O(1)}$ | Theorem 1, proof at the end of Part VI |

Move `thm:first-fpt` and `thm:linear` next to their proofs in Chapters 12 and 16. Use ordinary chapter numbering of the form `x.x` for both. In [the preamble](preamble.tex) give the main result a separate `maintheorem` environment. Declare ordinary `theorem` and `corollary` after `lemma` and share its chapter counter. This keeps the next result from receiving the next standalone number. Preserve `proof:first-fpt`, `proof:linear`, `part:degree` and the other semantic labels. Use `\ref` for the theorem numbers and link the table to the proofs. Check the full, partial and outline modes for unresolved references and duplicate destinations.

### Changes before Part VI

| Location | Planned changes |
| --- | --- |
| [Preface](preface.tex), [abstract](abstract.tex), Chapter 1 | Start with the freedom left after one graph match. State the strongest result once, keep the bound in `equation*`, and update the comparison, polynomial range, figures and reading guide. Remove the assertion that the preprint is used only for comparison. Cover all partial-copy branches of the abstract. |
| Chapters 2–3 | Give the output word, bit accounting, two-root stabilizer, component classification and full group proof. Keep the flag construction. Add a figure of two interchangeable components and an unmatched type to illustrate the kernel and permutations of copies. |
| Chapters 4–5 | Separate general-purpose string bounds from small-domain applications. State the exact input and output of each external result. Bring the elementary model and field constructions required for the coset chain forward from Chapter 17. Leave the movement-specific block lemmas in Part VI. |
| Chapter 6 | Insert the chain lemma and the new listed merge. Show a small coset tree above an action on rows. Explain how the projection and the single shared variable prevent incompatible matches of repeated leaves. State the call count apart from the enumeration time. |
| Chapters 7–10 | Give the dimension-sensitive table and affine arguments. State a general criterion for a separating family of coordinate projections so Part VI can instantiate it. Recheck calls and covers at every structural transition. Keep the height proof unless an actual hypothesis changes. |
| Chapters 11–12 | Replace the count at the two substitutions and the faithful recurrence. Include the small cyclic solver with the actual wreath top. Prove the transfer and the enumeration result with generators. |
| Chapters 13–16 | Keep the single-exponential proof, checking any changed interfaces. Identify the exact algebraic statements reused in the last part. Give the single-exponential result its ordinary chapter number and prove it without using Part VI. |

### New Part VI — Quasipolynomial dependence on the degree

Each chapter opens with the question passed to it by the preceding calculation. The proposed division gives separate space to the nonconstant iteration and to the cross-characteristic arguments.

| Chapter | Working title and purpose | Outline |
| --- | --- | --- |
| 17 | **The cost of simultaneous simple quotients.** Begin with the $r$ copies of $\operatorname{GL}_r(2)$ from the old final chapter. Explain why counting all elements loses a logarithm. Derive the field-sensitive estimate and construct the families of commuting blocks. | 3·3, 5·6–7 |
| 18 | **What a short list of vectors detects.** Relate primal and dual marks to movement, lift small perfect groups simultaneously and derive the index bound for moving positions. Retain the shear example. | 5·5–8 |
| 19 | **Cyclic spaces under a change of group.** Explain why an action given only on the subgroup must survive restriction. Prove additive dimension estimates and the $p$-group and central-kernel reduction. | 3·4, 5·9–10 |
| 20 | **Comparing a batch of named positions.** Derive the two kernels, the row algebras, the finite-field center choices and the squared-dimension estimate. Show the distinction between a cached answer and a new comparison using one worked block. | 5·11–12 |
| 21 | **Small simple sections.** Prove the change to a new product, carry all translations back and prove the fixed eight-change bound. Explain why it supplies the endpoint of the next chapter. | 5·13–14 |
| 22 | **Two representations of the same group.** Separate inherited width and contraction. Display both quantities on a single diagram of a group change. Close the weighted sum and the named subspace theorem. | 5·15–16 |
| 23 | **Rational coordinates in different characteristics.** Give the four family arguments and fit their projections into the fourth tensor power. Make the direction of the module maps visible. | 3·5–8, 7·3 |
| 24 | **From local coordinates to graph isomorphism.** Name the heavy positions, compare their spans, restore the light positions, the true subgroup and both scalar conditions. Apply the transfer. End with a complete graph example and the question of polynomial time. | 6·19–20, 7·3–5, 11·4, 12·1 |

Use the existing title and author block, shaded definitions with named objects emphasized, connecting prose, and `\eqref` for distant estimates. Link the TeX source to exact outline paths in comments only. Keep the mathematical exposition independent of the outline, archival identifiers and code. Update [main.tex](main.tex), the outline mode, contents breaks, figures, Appendix C, all three indexes, the references and the source acknowledgments. Recheck Appendices A and B only for changed dependencies or statements.

### End with all maps between the two drawings

Return to the [Petersen example](chapters/01-introduction.tex). Label its vertices by pairs from $\mathbb Z/5\mathbb Z$,

$$
         u_i=\{2i,2i+1\},\qquad v_i=\{2i+2,2i+4\}.
$$

Check that adjacency is disjointness. The five stars are exactly the independent sets of size four. Indeed a pairwise intersecting family of distinct pairs without a common letter is contained in a triangle. An automorphism therefore permutes the five stars, and the intersection of two stars recovers their vertex. Permutations of the five letters realize all these actions. The resulting group is $S_5$ on the ten pairs. The actions on pairs induced by $(0\,1)$ and $(0\,1\,2\,3\,4)$ give a concise example of a generating set. The root stabilizer has order 12, the root has orbit size 10 and one witness describes all 120 isomorphisms after composition with the group. Conjugate to the second drawing and account for both generator lists in the output example. The algorithm can of course return other generators.

For the comparison put $L=\log(\delta+2)$ and $X=\log(n+2)$. Then $1\le L\le X$. Compare $L^2+X$ with $LX$ in [Hajiaghayi–JafariRaviz, version 2, Theorem 1.1](https://arxiv.org/pdf/2611.01399v2#page=2). The ratio $L/X+1/L$ is at most two and tends to zero when $L\to\infty$ and $L=o(X)$. Compare asymptotic upper bounds, without asserting an ordering of running times on particular inputs. For $\log(d+2)=O(\sqrt X)$ the new bound is polynomial. At $d=n-1$ it gives $2^{O(X^2)}$. Discuss which local searches and small-domain tests would still have to improve to reach polynomial time. Do not interpret these expenses as lower bounds.

## Acceptance checks

Keep [the outline references](../Pseudo-Proofs/references.md), [the bibliography](references.bib) and [Appendix C](appendices/c-external.tex) synchronized. Add the arbitrary-group string proposition to the outline. The bibliography already contains `HJ26`. Record the exact version and the proposition actually invoked. Separate the theorem used to solve small strings from the graph theorem used for comparison. Where a citation supplies only a structural bound, write out the effective construction and the cost of the search.

| When | Evidence required |
| --- | --- |
| Graph output | Trace the empty graph, one vertex, independent edges with isolates, a path with several root orbits, the Petersen pair and a negative pair with unequal type multiplicities. For $k$ equal components of type $C$, check the order $\lvert\operatorname{Aut}(C)\rvert^k k!$ and a generating set for both the kernel and the image. Verify that the representative and the two stabilizers describe the same coset. |
| Table and structural transfer | Independently check the chain construction, a star with $q>d$, a nonfaithful row action and a transitive simple factor with nontrivial centralizer. Trace every external loop of the two structural reductions. A power of $\mathfrak q_d$ in the continuing child count is a reason to stop and repair the proof. |
| Named groups | Audit the short test, central-kernel reduction, squared charge, passive solver and repeated changes independently. Test diagonal subgroups, a field extension with nontrivial center action, a normal $p$-kernel, empty active and passive sets and characteristics two and odd. Check all polynomial exponents for uniformity. |
| Return to vectors | Check the four families over the actual field, multiple orbits of lines, zero coordinates, nontrivial scalar kernels and diagonal correlations of equal factors. Require a proof of both shortcuts or the specified fallback. |
| Entire outline | Read the proof independently from the outline alone. Run strict namespace, dense-line, link, dependency and KaTeX checks. Match all statements to proofs and references. Rebuild the overview and HTML with prerequisite-to-conclusion arrows. Recheck the three graph conclusions from the bottom up. |
| Each changed paper chapter | After writing, obtain two independent readings, one for mathematics and one for algorithms, bit cost and links to preceding results. Resolve material objections in the outline first. Keep at most five subagents running at any time. |
| Complete manuscript | Verify every output example, the three substitutions, the comparison and the external theorem numbers. Check the full, outline and partial versions, references, mathematical displays and page anchors in the approved PDF build. Update page links only once pagination is final. |

Keep the [Lean M2 statement](../Lean-M2/Isomorphism/Quartic/OfCFSG.lean#L109) and its encoding distinct in [the verification note](verification.tex). It concerns the earlier conditional quartic bound and witness output. No formal verification of the stronger time bounds or the new generator output is implied. Website, poster, publication and repository pushes are separate release tasks.
