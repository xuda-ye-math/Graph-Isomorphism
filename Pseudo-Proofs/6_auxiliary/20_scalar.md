---
namespace: 6_auxiliary/20_scalar
imports:
  - ../2_groups/1_presentations.md
  - ../2_groups/2_sections.md
  - ../4_tables/1_labels.md
  - ../5_positions/2_lifts.md
  - ../5_positions/3_batches.md
  - ../5_positions/4_ordinary.md
  - ../5_positions/5_frames.md
  - ../5_positions/8_supplement.md
  - ../5_positions/9_named.md
  - ../5_positions/16_iteration.md
  - 19_light.md
---

# One scalar layer for moving linear positions

Fixing the names of the expensive positions makes their whole product available for one span comparison. To use this comparison we still need rows on which small perfect subgroups can be detected. Moving an entire summand costs its dimension in the movement estimate. At a fixed summand we may instead have a single difference of rank one. We use different marks for these two contributions.

<a id="6_auxiliary/20_scalar::def::linear_mixed"></a>`def::linear_mixed` << [5_positions/3_batches::def::mixed](../5_positions/3_batches.md#5_positions/3_batches::def::mixed), [5_positions/5_frames::def::linear_positions](../5_positions/5_frames.md#5_positions/5_frames::def::linear_positions), [5_positions/5_frames::def::induced](../5_positions/5_frames.md#5_positions/5_frames::def::induced), [6_auxiliary/19_light::def::row_cost](19_light.md#6_auxiliary/19_light::def::row_cost)

**Definition (Scalar input with linear positions).**
Use [mixed](../5_positions/3_batches.md#5_positions/3_batches::def::mixed) with $C=F\,1_V$, $p=\operatorname{char} F$ and $k$ positions. Give each local position a listed group $G_i\le\operatorname{GL}_{n_i}(E_i)$, identical within each type. For movement and cost only, a letter is a trivial local group on a one-dimensional binary space. Choose integers
$$
 \begin{aligned}
    u&\ge\max(5,k),\qquad \lambda_u=\lceil\log(u+2)\rceil,\\
    w_i&=n_i\lceil\log|E_i|\rceil,\qquad W=\sum_i w_i,\qquad
    \mathfrak r\ge\max\bigl(\{3,\lambda_u\}\cup\{w_i:1\le i\le k\}\bigr).
 \end{aligned}
$$
Call a position heavy if $w_i\ge\lambda_u$, and light otherwise. Require $\operatorname{char} E_i=p$ at every heavy position. Light positions can have arbitrary fields. Give the projective action of the full ambient group, with the commutation on disjoint local supports, and $H$ by its joint generators. Let $N$ include the explicit data of [named](../5_positions/9_named.md#5_positions/9_named::def::named). We seek the entire transporter of $Fx$ to $Fy$ in $H$.

---

<a id="6_auxiliary/20_scalar::lem::heavy_span"></a>`lem::heavy_span` << [def::linear_mixed](#6_auxiliary/20_scalar::def::linear_mixed), [5_positions/3_batches::def::batch](../5_positions/3_batches.md#5_positions/3_batches::def::batch), [5_positions/9_named::def::named](../5_positions/9_named.md#5_positions/9_named::def::named)

**Lemma (The span comparison).**
After fixing heavy names individually and separating them into singleton types, take any batch containing all of them and at most $12\mathfrak r$ light positions. The span coset of [row_cost](19_light.md#6_auxiliary/19_light::def::row_cost) can be computed in $2^{O(W+u+\mathfrak r^2)}N^{O(1)}$ bit operations.

**Proof.**
Scalars preserve every subspace. In $M_B$ the heavy groups form an independent product. Enumerate the light part, including the allowed letter permutations. Its log order is at most
$$
  \sum_{i\in B\ {\rm light}}\ell_i+12\mathfrak r\log\max(2,k)
        =O(\mathfrak r\lambda_u^2)
        =O(\mathfrak r^2+u),
$$
since $\ell_i\le n_i w_i\le w_i^2$ and $\lambda_u^4=O(u)$. Pull the target span back by each representative. Compare the two subspaces under the full heavy product by [subspace](../5_positions/16_iteration.md#5_positions/16_iteration::cor::subspace), with trivial solvable factor. All its local fields have characteristic $p$. Its maximum width parameter is at most $\mathfrak r$, and its total weight is at most $W$. Append the light representative and combine all successful pieces by [cosets](../2_groups/1_presentations.md#2_groups/1_presentations::lem::cosets). This gives the full answer in $M_B$ before imposing the correlations of $H$. $\blacksquare$

---

## Rows and their matching

<a id="6_auxiliary/20_scalar::def::marks"></a>`def::marks` << [def::linear_mixed](#6_auxiliary/20_scalar::def::linear_mixed), [5_positions/3_batches::def::entry](../5_positions/3_batches.md#5_positions/3_batches::def::entry), [5_positions/5_frames::def::frames](../5_positions/5_frames.md#5_positions/5_frames::def::frames), [5_positions/5_frames::def::induced](../5_positions/5_frames.md#5_positions/5_frames::def::induced)

**Definition (Whole positions and vectors on one row).**
For a nonempty batch $B$ use $P_B,U_B,s,A_B$ of [entry](../5_positions/3_batches.md#5_positions/3_batches::def::entry). Here $A_B$ consists of scalars on $U_B$. Replace the test triples by a marked row $\xi$ consisting of three ordered lists in $B$. Allow all lengths and values subject to the following rules.

1. Choose distinct positions $I$ with $\sum_{i\in I}n_i\le8\mathfrak r$. For each $i\in I$ mark one point in its regular fiber, or the letter itself if $i$ is a letter.
2. Outside $I$ mark at most $4\mathfrak r$ vectors or covectors. Record the position and the choice of space or dual even for a zero entry. Positions in this list may repeat.
3. Append nothing, at most $1+\lfloor\log|B|\rfloor$ plain position names, or one regular point with its position. Positions used in either earlier list may be used again.

The row stabilizer $L_\xi\le P_B$ fixes every recorded position and value. Regular points move by the regular arrows, vectors by the local matrices and covectors by their duals. Form $D_{L_\xi}$ and $D_{*,B}$ as in [entry](../5_positions/3_batches.md#5_positions/3_batches::def::entry) and use them in the relaxed entries.

Types preserve the position budgets, the variances and the exclusion of $I$ in the second list. Thus every allowed span map conjugates the row stabilizer to the corresponding target stabilizer. The lift rules, composition and exact-solution inclusion of [compatible](../5_positions/3_batches.md#5_positions/3_batches::lem::compatible) apply to this family.

---

<a id="6_auxiliary/20_scalar::lem::rows"></a>`lem::rows` << [def::marks](#6_auxiliary/20_scalar::def::marks), [2_groups/1_presentations::def::table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table), [2_groups/1_presentations::def::intersection](../2_groups/1_presentations.md#2_groups/1_presentations::def::intersection), [6_auxiliary/19_light::def::light](19_light.md#6_auxiliary/19_light::def::light)

**Lemma (Matching all marked rows).**
Given the span coset, one branch of a batch pair can be solved with $2^{O(\mathfrak r^2)}$ complementary mixed comparisons and $2^{O(k+\mathfrak r^2)}N^{O(1)}$ further bit operations.

**Proof.**

1. **Count.** Each whole mark costs $O(\lambda_u)+\lceil\ell_i\rceil$ bits, with $\ell_i\le n_i\mathfrak r$. The sum is $O(\mathfrak r^2)$. Each vector or covector costs $O(\lambda_u+\mathfrak r)$ bits. The additional tests cost $O(\lambda_u^2+\mathfrak r^2)$ bits. This bounds the log count of ordered rows, prefixes and ordered pairs by $O(\mathfrak r^2)$. A row stabilizer has index at most the number of rows. Compute orbits, representatives and stabilizers on these marks. Evaluating a mark uses only a matrix, a dual matrix or a regular arrow. Even writing all the auxiliary vector domains costs only $2^{O(\mathfrak r)}N^{O(1)}$.

2. **One row pair.** Use the aligned space $U=U_B$ and the independent product $P_B\times Y_B$ of [supports](19_light.md#6_auxiliary/19_light::lem::supports). For a target row $\eta$ enumerate the left cosets $g_1L_\eta$ in $P_B$. The source is $\eta^{g_1^{-1}}$. With the aligned target $z$ the row condition on this coset is
   $$
          xs(g_1)\rho(v)f=z,\qquad v\in Y_B,\quad f\in D_{L_\eta}^\times .
   $$
   This uses $s(g_1l)\in s(g_1)D_{L_\eta}^\times$ and commutation with the complementary group. Construct the algebra from stabilizer generators and $A_B$ by repeated products as in [supports](19_light.md#6_auxiliary/19_light::lem::supports). Compute the full answer for $v$ once, take its product with $g_1L_\eta$ and store it for the row pair. The row equations are transports of cyclic subspaces with their labels, so satisfy the rectangle rule. They include the required row permutation.

3. **Combining entries.** Separate by the three lengths and kinds of marks, including each variance. These choices are invariant. Within a choice, process pairs of prefixes from longer to shorter. Store the coset sending the first prefix to the second and passing every complete row extending it.

   A leaf has the stored entry of part 2. For an internal pair first require that the whole prefix be transported. The next allowed positions are carried bijectively to the allowed target positions. Indeed the weight remaining for the first list is unchanged, exclusion of $I$ in the second list is preserved, and all values at a permitted position are allowed.

   For one next position and its proposed image, try every local arrow of the type. Impose that arrow by prescribing the image of a regular point. It determines the images of **all** possible next marks there. Intersect with the stored answers for these extensions and combine the successful pieces. Empty extension families impose no further condition. There are at most $|G_i|$ choices of a local arrow for the prescribed position image. For each choice scan all admissible next values there, at most $|G_i|+2^{w_i+1}+1$, intersecting with one stored result per value.

   On the allowed positions split the source set in half, try every image of the first half of the right size, and intersect the two answers, as in [subsets](../4_tables/1_labels.md#4_tables/1_labels::lem::subsets). At each stage require the given subset image and every extension test there. Following a prefix, a subset and each of its extensions forward, backward and forward along three successful maps proves ternary closure by the rectangle rule. Thus each union is exactly a coset when nonempty.

   The split has $2^{O(k)}$ subset states per prefix pair. Even allowing $2^{O(\mathfrak r^2)}$ operations for local arrows and values at each state keeps the total within $2^{O(k+\mathfrak r^2)}$ times a polynomial in the explicit data. All intersections, including those between the different choices of lengths, use [equalizer](../5_positions/4_ordinary.md#5_positions/4_ordinary::lem::equalizer) on the actual regular and letter domains. Prefix pairs are computed once. This procedure makes no further calls on the complement.

4. **One correcting map.** For a surviving pair $(g,v)$ the complementary translates of $xs(g)\rho(v)$ span $U$. Every correcting map commutes with the complementary action and gives the same value $z$ on this vector. Thus all the correcting maps agree on $U$. Their common value and inverse lie in every target algebra because every target row occurs. The common unit is sufficient in the other direction. Restore the span representative, intersect with $H_B^\circ$ and restore the branch representative in the order of [supports](19_light.md#6_auxiliary/19_light::lem::supports). This proves the claimed bound and gives exactly the prescribed entry. $\blacksquare$

---

<a id="6_auxiliary/20_scalar::lem::detect"></a>`lem::detect` << [def::marks](#6_auxiliary/20_scalar::def::marks), [5_positions/2_lifts::def::lifts](../5_positions/2_lifts.md#5_positions/2_lifts::def::lifts)

**Lemma (A covering batch).**
Suppose $S$ is the source subgroup of a nonempty simultaneous answer to these relaxed entries. Let $Y\le S$ be eligible in [induced](../5_positions/5_frames.md#5_positions/5_frames::def::induced) and supported in a batch $B$ in the table. Then $Y$ stabilizes $Fx$.

**Proof.**

1. **Pure batch motions.** Each member of $S$ satisfies all the source-to-source conditions by composing with an inverse. The group $Y$ is trivial off $B$ and preserves each cut letter piece. Its sign there is trivial by perfection. Thus $Y\le M_B$ even with the discarded short complements. The span condition gives $Y\le P_B$. For $y_0\in Y$ the vector condition gives $x s(y_0)f=x$ for a unit $f$ of $D_{*,B}$, absorbing a scalar and moving the correction across the lift by conjugation. Both factors commute with the full complementary action. The translates of $x$ span $U_B$, so $s(y_0)=f^{-1}$ lies in every row algebra.

2. **A commuting stabilizer.** Choose $I=\mathcal M(Y)$ and mark regular points there. At each remaining position mark bases of $[V_i,Y]$ and of the annihilator of $V_i^Y$. Eligibility gives both budgets. The stabilizer $L$ of this row with empty extra test is trivial on the moved positions. At each fixed position with nonidentity $Y$-action it fixes the name. The two products of differences of a $Y$-matrix and an $L$-matrix vanish there by the argument of [frame_separation](../5_positions/5_frames.md#5_positions/5_frames::thm::frame_separation). The untouched positions are trivial for $Y$ and can be permuted among themselves by $L$. Hence $[Y,L]=1$.

3. **The extra test.** For any subgroup of $L$ mapping onto a nonabelian simple group, if the map kills the kernel on positions, use [short_points](../2_groups/2_sections.md#2_groups/2_sections::thm::short_points) on the position image. Otherwise use the one-local-coordinate argument of [slot_points](../5_positions/2_lifts.md#5_positions/2_lifts::lem::slot_points). Fixing a regular point forces the entire local arrow to be trivial. Thus the subgroups obtained by appending the extra tests meet the hypotheses of [commuting_orbits](../5_positions/2_lifts.md#5_positions/2_lifts::lem::commuting_orbits). By [commuting_lifts](../5_positions/2_lifts.md#5_positions/2_lifts::lem::commuting_lifts) all $s(Y)$ lie in $A_B^\times$. Here they are scalars on $U_B$, which contains $x$. $\blacksquare$

---

<a id="6_auxiliary/20_scalar::thm::scalar"></a>`thm::scalar` << [def::linear_mixed](#6_auxiliary/20_scalar::def::linear_mixed), [def::marks](#6_auxiliary/20_scalar::def::marks), [6_auxiliary/19_light::def::light](19_light.md#6_auxiliary/19_light::def::light), [5_positions/3_batches::def::batch](../5_positions/3_batches.md#5_positions/3_batches::def::batch)

**Theorem (Scalar transport).**
There is a deterministic algorithm returning emptiness or the entire line transporter in $H$ with no external requests in
$$
                  2^{O(W+u+\mathfrak r^2)}N^{O(1)}
$$
bit operations.

**Proof.**

1. **Name and split.** Handle zero vectors and empty position sets directly. Name the heavy positions by the orbit of their ordered tuple in $H$. Its log size is at most $W$ since each name costs at most $\lambda_u$. In each right coset move the target back. Give the heavy positions singleton types and restrict the ambient action. The actual group is the pointwise stabilizer of these names.

   On any remaining problem entirely on light positions use [light_transport](19_light.md#6_auxiliary/19_light::thm::light_transport) with this same $u$. Indeed $a_i=\max(1,\lceil\ell_i\rceil)\le w_i^2\le\lambda_u^2$ and $h(a_i)\le1+2\log w_i=O(w_i)$. The cost is $2^{O(W+u)}N^{O(1)}$ even with nonscalar coefficients. This disposes of the problem at once if there are no heavy positions.

2. **One layer.** Take the union of the heavy set with every subset of at most $12\mathfrak r$ light positions, including the empty subset. These batches form an invariant family. For each pair in one orbit take the branches of [products](../5_positions/3_batches.md#5_positions/3_batches::lem::products), including the signs and the frozen complements of size less than five. At most $2^{2k}48^k$ branches occur.

   Use [heavy_span](#6_auxiliary/20_scalar::lem::heavy_span) and [rows](#6_auxiliary/20_scalar::lem::rows), calling only light transport on the complements. Its matrices act on subspaces of the original module. Supply bases of the restricted algebras and compressed lists on the original domains. Thus the polynomial cost is in the original data. The empty complement requires just a unit test.

   The outer entries are compatible by [marks](#6_auxiliary/20_scalar::def::marks). Solve them by [subsets](../4_tables/1_labels.md#4_tables/1_labels::lem::subsets) with [equalizer](../5_positions/4_ordinary.md#5_positions/4_ordinary::lem::equalizer). Every exact answer survives. Write a nonempty result as $Sz$ in the current coordinates.

3. **Removing the relaxation.** Every eligible perfect subgroup of $S$ has support at most $12\mathfrak r$ by [mobile](../5_positions/5_frames.md#5_positions/5_frames::lem::mobile). One of the batches contains it, so [detect](#6_auxiliary/20_scalar::lem::detect) proves that their normal join $K$ fixes $Fx$. By [supplement_index](../5_positions/8_supplement.md#5_positions/8_supplement::thm::supplement_index) compute $K$ and a solvable subgroup $J_0$ with $[S:KJ_0]\le 2^{O(W)}$.

   In each branch $KJ_0rz$ compare $Fx$ with $(Fy)\rho(rz)^{-1}$ under $J_0$. As in [exact](../5_positions/3_batches.md#5_positions/3_batches::prop::exact) the endomorphisms with image in a subspace encode it under a genuine conjugation action. Use the fixed solvable class there. For an answer $Dw$ take $KDwrz$. This is exact since $K$ fixes the source line and is normal in $S$.

   Merge the successes, append the heavy-name representatives and combine by [cosets](../2_groups/1_presentations.md#2_groups/1_presentations::lem::cosets). Since $k\le W$ and the construction makes only one such layer, all costs fit the display. $\blacksquare$
