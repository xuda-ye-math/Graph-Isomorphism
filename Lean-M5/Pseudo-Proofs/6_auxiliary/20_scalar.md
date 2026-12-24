---
namespace: 6_auxiliary/20_scalar
imports:
  - ../2_groups/1_presentations.md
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

After we fix the heavy names, an entire light part of a batch costs little enough to enumerate. We can therefore require its action to be trivial in every test subgroup. All the marks still to be matched are vectors and covectors at fixed names.

<a id="6_auxiliary/20_scalar::def::linear_mixed"></a>`def::linear_mixed` << [5_positions/3_batches::def::mixed](../5_positions/3_batches.md#5_positions/3_batches::def::mixed), [5_positions/5_frames::def::linear_positions](../5_positions/5_frames.md#5_positions/5_frames::def::linear_positions), [5_positions/5_frames::def::induced](../5_positions/5_frames.md#5_positions/5_frames::def::induced), [5_positions/9_named::def::named](../5_positions/9_named.md#5_positions/9_named::def::named), [6_auxiliary/19_light::def::row_cost](19_light.md#6_auxiliary/19_light::def::row_cost)

**Definition (Scalar input with linear positions).**
Use [mixed](../5_positions/3_batches.md#5_positions/3_batches::def::mixed) with $C=F\,1_V$, $p=\operatorname{char} F$ and $k$ positions. Give each local position a listed group $G_i\le\operatorname{GL}_{n_i}(E_i)$, identical within each type. For movement and cost only, a letter is a trivial local group on a one-dimensional binary space. Choose integers
$$
 \begin{aligned}
    u&\ge\max(5,k),\qquad \lambda_u=\lceil\log(u+2)\rceil,\\
    w_i&=n_i\lceil\log|E_i|\rceil,\qquad W=\sum_i w_i,\qquad
    \mathfrak r\ge\max\bigl(\{3,\lambda_u\}\cup\{w_i:1\le i\le k\}\bigr).
 \end{aligned}
$$
Call a position heavy if $w_i\ge\lambda_u$, and light otherwise. Require $\operatorname{char} E_i=p$ at every heavy position. Light positions can have arbitrary fields. Give the projective action of the full ambient group, with the commutation on disjoint local supports, and $H$ by its joint generators. Let $N$ include the explicit data of [named](../5_positions/9_named.md#5_positions/9_named::def::named). We seek the entire transporter of $Fx$ to $Fy$ in $H$. After fixing the heavy names, use $\mathcal H,\mathcal L$ and $t=12\mathfrak r\lambda_u^2$ from [induced](../5_positions/5_frames.md#5_positions/5_frames::def::induced).

---

<a id="6_auxiliary/20_scalar::lem::heavy_span"></a>`lem::heavy_span` << [def::linear_mixed](#6_auxiliary/20_scalar::def::linear_mixed), [5_positions/3_batches::def::batch](../5_positions/3_batches.md#5_positions/3_batches::def::batch), [5_positions/9_named::def::named](../5_positions/9_named.md#5_positions/9_named::def::named)

**Lemma (The span comparison).**
After fixing heavy names individually and separating them into singleton types, take any batch containing all of them and at most $t$ light positions. The span coset of [row_cost](19_light.md#6_auxiliary/19_light::def::row_cost) can be computed in $2^{O(W+u+\mathfrak r^2)}N^{O(1)}$ bit operations.

**Proof.**
Scalars preserve every subspace. In $M_B$ the heavy groups form an independent product. Enumerate the light part, including the allowed letter permutations. Since $\ell_i\le w_i^2$, its log order is bounded by
$$
    \sum_{i\in B\cap\mathcal L}\ell_i+t\log\max(2,k)
      \le t(\lambda_u^2+\lambda_u)
      =O(\mathfrak r\lambda_u^4)=O(\mathfrak r^2+u).
$$
The last step uses $2\mathfrak r\lambda_u^4\le\mathfrak r^2+\lambda_u^8$ and $\lambda_u^8=O(u)$. For each light choice pull back the target span. Compare the two subspaces under the full heavy product by [subspace](../5_positions/16_iteration.md#5_positions/16_iteration::cor::subspace) with trivial solvable factor. All heavy fields have characteristic $p$, the width is at most $\mathfrak r$ and the weight is at most $W$. Append the light choice on the right and merge the successes by [cosets](../2_groups/1_presentations.md#2_groups/1_presentations::lem::cosets). This gives the full coset in $M_B$ before imposing the correlations in $H$. $\blacksquare$

---

## Tests with trivial light action

<a id="6_auxiliary/20_scalar::def::marks"></a>`def::marks` << [def::linear_mixed](#6_auxiliary/20_scalar::def::linear_mixed), [5_positions/3_batches::def::entry](../5_positions/3_batches.md#5_positions/3_batches::def::entry), [5_positions/5_frames::def::frames](../5_positions/5_frames.md#5_positions/5_frames::def::frames), [5_positions/5_frames::def::induced](../5_positions/5_frames.md#5_positions/5_frames::def::induced)

**Definition (A heavy frame and its test subgroup).**
Use a batch $B$ as in [heavy_span](#6_auxiliary/20_scalar::lem::heavy_span), with $P_B,U_B,s,A_B$ of [entry](../5_positions/3_batches.md#5_positions/3_batches::def::entry). Here $A_B$ consists of the scalars on $U_B$. A row $\xi$ is a heavy frame of length at most $4\mathfrak r$, including its ordered position names and choices of space or dual. Allow the empty frame, zero entries and repetitions.

Let $L_\xi\le P_B$ fix every vector and covector of this frame and act trivially on the entire light part of $B$. Thus $L_\xi$ can be strictly smaller than the stabilizer of the row. Put
$$
              D_{L_\xi}=\sum_{l\in L_\xi}s(l)A_B,\qquad
              D_{*,B}=\bigcap_{\xi}D_{L_\xi}.
$$
Use this intersection in the relaxed entry of [entry](../5_positions/3_batches.md#5_positions/3_batches::def::entry). In every map between the allowed spans, the heavy names are fixed, the values move by the local matrices or their duals, and the light parts correspond bijectively. Hence conjugation carries each test subgroup to the one for the transported row. The lift and composition arguments of [compatible](../5_positions/3_batches.md#5_positions/3_batches::lem::compatible) give compatibility and inclusion of all exact solutions. We prove separation for these new tests below.

---

<a id="6_auxiliary/20_scalar::lem::rows"></a>`lem::rows` << [def::marks](#6_auxiliary/20_scalar::def::marks), [2_groups/1_presentations::def::table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table), [2_groups/1_presentations::def::intersection](../2_groups/1_presentations.md#2_groups/1_presentations::def::intersection), [6_auxiliary/19_light::def::light](19_light.md#6_auxiliary/19_light::def::light)

**Lemma (Matching the heavy frames).**
Given the span coset, a branch of a batch pair can be solved with $2^{O(u+\mathfrak r^2)}$ complementary mixed comparisons and $2^{O(u+\mathfrak r^2)}N^{O(1)}$ further bit operations.

**Proof.**

1. **Rows and indices.** Use the alignment of [supports](19_light.md#6_auxiliary/19_light::lem::supports), writing $h_0$ for the branch representative, $g_0$ for a span representative and $z$ for the aligned target in $U=U_B$. Reject an empty span coset. Work first in $P_B\times Y_B$. By [frame_join](../5_positions/5_frames.md#5_positions/5_frames::lem::frame_join) there are $2^{O(\mathfrak r^2)}$ frames, including all prefixes.

   To compute $L_\xi$ take point stabilizers on the marks and on the regular identity points of all light positions in $B$. For letters use the letters themselves. Its index is bounded by the product of the size of the frame orbit and the order of the light part from [heavy_span](#6_auxiliary/20_scalar::lem::heavy_span). Thus all row and coset pairs number at most $2^{O(u+\mathfrak r^2)}$.

2. **One entry.** For a target row $\eta$ enumerate the left cosets $g_1L_\eta$ in $P_B$. Each determines one source row $\xi=\eta^{g_1^{-1}}$ since $L_\eta$ fixes $\eta$. The row test for $(g,v)$ sending $\xi$ to $\eta$ is
   $$
            (xD_{L_\xi})s(g)\rho(v)=zD_{L_\eta}.
   $$
   Conjugation transports the two algebras and $\rho(v)$ commutes with them. This is transport of a row together with its cyclic subspace, so the entries satisfy the rectangle law of [table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table). On $g_1L_\eta$ the condition is equivalent to
   $$
              xs(g_1)\rho(v)f=z,\qquad v\in Y_B,\quad f\in D_{L_\eta}^\times .
   $$
   Indeed $s(g)D_{L_\eta}^\times=s(g_1)D_{L_\eta}^\times$, and [units](../5_positions/2_lifts.md#5_positions/2_lifts::lem::units) converts the cyclic subspace equality to a unit condition.

   Compute the algebra from the test subgroup generators and $A_B$ as in [supports](19_light.md#6_auxiliary/19_light::lem::supports). Make one mixed call on the complement. For a nonempty answer $A v_0$ the piece is
   $$
            (g_1L_\eta)\times(A v_0)=(L_\xi\times A)(g_1,v_0).
   $$
   Several pieces can have the same ordered row pair. Merge **all** of them by [cosets](../2_groups/1_presentations.md#2_groups/1_presentations::lem::cosets), using ternary closure of that entry. This is the only stage making complementary calls.

3. **Prefixes.** Fix the ordered heavy names and the variance at each mark. These data are invariant. For each pair of prefixes of the same length store the coset carrying one prefix to the other and passing every complete row extending the source prefix. At full length use the entries from part 2.

   At a shorter pair, impose the prefix images by point constraints. The next position is already named. Try each of its local matrices, prescribing the image of the regular identity point. The matrix determines a bijection of the next values, using the dual action for a covector. For every possible value intersect with the stored answer for that extension and its prescribed image.

   Merge the successes over the matrices. Along three successful maps taken forward, backward and forward, complete extensions follow the same three prefix images, so the rectangle law gives every required entry for the product. This proves ternary closure at the prefix pair.

   Intersect the empty-prefix answers for all invariant choices. There are $2^{O(\mathfrak r^2)}$ prefix pairs, counting all choices, at most $2^{\mathfrak r^2}$ matrices per next name and $2^{\mathfrak r}$ values per matrix. Compute each pair only once. Use [equalizer](../5_positions/4_ordinary.md#5_positions/4_ordinary::lem::equalizer) on at most $k\le u$ positions for every intersection.

4. **One correcting map.** For a surviving pair $(g,v)$ put $w=xs(g)\rho(v)$. Its translates under the full complementary group span $U$, since the batch lift is invertible there and commutes with this group. Every row correction $f$ commutes with the same group and satisfies $wf=z$. Thus all corrections agree on a spanning family. Every target row occurs, so this common map and its inverse belong to every target algebra. Conversely a unit of their intersection suffices. If $Q$ is the resulting independent answer, return
   $$
                        \bigl((Qg_0)\cap H_B^\circ\bigr)h_0
   $$
   as in [supports](19_light.md#6_auxiliary/19_light::lem::supports). The last intersection imposes precisely the retained dependence between the batch and its complement. $\blacksquare$

---

<a id="6_auxiliary/20_scalar::lem::detect"></a>`lem::detect` << [def::marks](#6_auxiliary/20_scalar::def::marks), [5_positions/2_lifts::def::lifts](../5_positions/2_lifts.md#5_positions/2_lifts::def::lifts)

**Lemma (A covering batch).**
Suppose $S$ is the source subgroup of a nonempty simultaneous answer to these relaxed entries. Let $Y\le S$ be eligible in [induced](../5_positions/5_frames.md#5_positions/5_frames::def::induced) and supported in a batch $B$ in the table. Then $Y$ stabilizes $Fx$.

**Proof.**

1. **Pure batch motions.** Each member of $S$ satisfies the source-to-source conditions by composing with an inverse. The group $Y$ is trivial outside $B$, and its sign on each cut letter piece is trivial by perfection. Thus $Y\le M_B$. The span condition gives $Y\le P_B$. For each $y_0\in Y$ the vector condition gives $x s(y_0)f=x$ for some $f\in D_{*,B}^\times$, absorbing a scalar and conjugating the correction across the lift. Both maps commute with the complementary ambient action, and the translates of $x$ span $U_B$. Hence $s(y_0)=f^{-1}$ lies in every row algebra.

2. **Commutation.** At the heavy positions take the basis frame of the differences and the annihilators of the fixed spaces as in [frame_join](../5_positions/5_frames.md#5_positions/5_frames::lem::frame_join). The first eligibility inequality bounds its length. Let $L$ be its test subgroup. On every heavy space the two products of differences of a $Y$-matrix and an $L$-matrix vanish by the argument of [frame_separation](../5_positions/5_frames.md#5_positions/5_frames::thm::frame_separation). The entire light action of $L$ is trivial. Hence $[Y,L]=1$.

3. **Scalar commutators.** Here the lift defects belong to $A_B^\times=F^\times 1_{U_B}$. Fix $l\in L$. Since $l$ commutes with $Y$ in the group, there is a scalar $\chi_l(y)$ for each $y\in Y$ with
   $$
               s(l)^{-1}s(y)s(l)=\chi_l(y)s(y).
   $$
   Substitution of $s(y_1)s(y_2)$ cancels the scalar defect on both sides, so $\chi_l:Y\to F^\times$ is a homomorphism. It is trivial by perfection. Thus $s(Y)$ centralizes the span $D_L$ of the $s(l)$.

   By part 1 the same $s(Y)$ lies in $D_L$. Its matrices therefore commute with one another. The image of $Y$ in $\operatorname{PGL}(U_B)$ is both abelian and perfect, hence trivial. This fixes $Fx$ since $x\in U_B$. The argument uses scalar defects only at this outer layer. The complementary calls still allow nonscalar algebras. $\blacksquare$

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

2. **One layer.** Take the union of the heavy set with every subset of at most $t$ light positions, including the empty subset. These batches form an invariant family. For each pair in one orbit take the branches of [products](../5_positions/3_batches.md#5_positions/3_batches::lem::products), including the signs and the frozen complements of size less than five. At most $2^{2k}48^k$ branches occur.

   Use [heavy_span](#6_auxiliary/20_scalar::lem::heavy_span) and [rows](#6_auxiliary/20_scalar::lem::rows), calling only light transport on the complements. Its matrices act on subspaces of the original module. Supply bases of the restricted algebras and compressed lists on the original domains. Thus the polynomial cost is in the original data. The empty complement requires just a unit test.

   The outer entries are compatible by [marks](#6_auxiliary/20_scalar::def::marks). Solve them by [subsets](../4_tables/1_labels.md#4_tables/1_labels::lem::subsets) with [equalizer](../5_positions/4_ordinary.md#5_positions/4_ordinary::lem::equalizer). Every exact answer survives. Write a nonempty result as $Sz$ in the current coordinates.

3. **Removing the relaxation.** An eligible perfect subgroup of $S$ uses at most $t$ light positions, and every batch includes all heavy positions. Thus one batch contains its entire support, so [detect](#6_auxiliary/20_scalar::lem::detect) shows that it fixes $Fx$. Hence the normal join $K$ of all eligible subgroups fixes $Fx$. By [supplement_index](../5_positions/8_supplement.md#5_positions/8_supplement::thm::supplement_index) compute $K$ and a solvable subgroup $J_0$ with $[S:KJ_0]\le 2^{O(W)}$.

   Enumerate the right cosets $KJ_0r$ in $S$ by generator search. In each branch $KJ_0rz$ compare $Fx$ with $(Fy)\rho(rz)^{-1}$ under $J_0$. As in [exact](../5_positions/3_batches.md#5_positions/3_batches::prop::exact) the endomorphisms with image in a subspace encode it under a genuine conjugation action. Use the fixed solvable class there. For an answer $Dw$ take $KDwrz$. This is exact since $K$ fixes the source line and is normal in $S$.

   Merge the successes, append the heavy-name representatives and combine by [cosets](../2_groups/1_presentations.md#2_groups/1_presentations::lem::cosets). Since $k\le W$ and the construction makes only one such layer, all costs fit the display. $\blacksquare$
