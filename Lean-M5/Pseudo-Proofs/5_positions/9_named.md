---
namespace: 5_positions/9_named
imports:
  - ../2_groups/1_presentations.md
  - ../2_groups/3_services.md
  - ../3_algebra/1_fields.md
  - ../3_algebra/2_solvable.md
  - ../3_algebra/4_affine.md
  - 2_lifts.md
  - 3_batches.md
  - 5_frames.md
---

# Cyclic spaces under an action on a subgroup

The names of the matrix positions will stay fixed for the next several arguments. Their entries may be correlated. A projection can therefore discard information needed to evaluate a matrix. We retain the original labels until the action on the next comparison has been proved to descend.

## Input and elementary operations

<a id="5_positions/9_named::def::named"></a>`def::named` << [5_positions/3_batches::def::projective](3_batches.md#5_positions/3_batches::def::projective), [5_positions/5_frames::def::linear_positions](5_frames.md#5_positions/5_frames::def::linear_positions), [3_algebra/1_fields::def::field_data](../3_algebra/1_fields.md#3_algebra/1_fields::def::field_data), [2_groups/1_presentations::def::intersection](../2_groups/1_presentations.md#2_groups/1_presentations::def::intersection)

**Definition (Named positions and cyclic comparisons).**
Let $P$ be a solvable permutation group and $G_1,\ldots,G_s$ individually listed finite groups with their regular actions. Give by joint generators
$$
                    H\le P\times\prod_{i=1}^s G_i .
$$
The element of $H$ is the label. Only $H$ is given a projective right action $\rho$ on a space $V$ over a finite field $F$ of characteristic $p$. Use the same symbol for chosen matrix lifts. Let the unital algebra $C\le\operatorname{End}_F(V)$ commute with the lifts. For $x,y\in V$ a cyclic comparison asks for
$$
                 \{g\in H:(xC)\rho(g)=yC\}.
$$
Give the full answer on the joint domains. For a successful representative $g$ also give $c\in C^\times$ with $x\rho(g)c=y$. The criterion is independent of a change of lift since $F^\times 1\le C^\times$. Treat zero spaces and zero vectors directly. Both zero vectors give every label and unequal zero status gives none.

At the final application of this calculation $G_i\le\operatorname{GL}_{a_i}(q_i)$, each $q_i$ a power of $p$. Use $w_i=a_i\lceil\log q_i\rceil$, $W=\sum_iw_i$ and the integer bound $\mathfrak r$ of [linear_positions](5_frames.md#5_positions/5_frames::def::linear_positions). Intermediate calculations allow other listed groups and need no extension of the projective action to the ambient product.

Use $N\ge16$ to bound the explicit lengths, permutation degrees, dimensions, field degrees and $p$ by value. Charge a cyclic comparison its prime dimension $m=[F:\mathbb F_p]\dim_F V$. A comparison of two rank-$k$ subspaces of this module has charge $km$. An affine comparison is for a genuine affine action and has charge its prime dimension. Zero charges require no recursive calls.

---

<a id="5_positions/9_named::lem::operations"></a>`lem::operations` << [def::named](#5_positions/9_named::def::named), [2_groups/1_presentations::def::presentation](../2_groups/1_presentations.md#2_groups/1_presentations::def::presentation)

**Lemma (Operations with named factors).**
Subgroup operations, full coset intersection in this product, imposing another coset on a projected image, testing a fixed label and recovering a correcting unit when it passes take deterministic polynomial time in the explicit data. This includes subgroups of the product and restriction to any invariant quotient of the vector space for the indicated actions.

**Proof.**

1. **Equality of labels.** Use the permutation algorithms in [sift](../2_groups/1_presentations.md#2_groups/1_presentations::lem::sift), [maps](../2_groups/1_presentations.md#2_groups/1_presentations::lem::maps) and the polynomial operations of [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic). For intersection first take independent pairs from the two cosets. At each listed coordinate keep just the pairs with equal entry. On that pair of regular domains this asks for membership of the pair in a diagonal of size $|G_i|$. List the image of the current pair coset there, of size at most $|G_i|^2$. The surviving image is a coset or empty. Take its full preimage within the current coset, preserving both projection kernels.

   Once all listed coordinates agree, impose equality of the two permutations from $P$ on the remaining image in $P^2$. This is the stabilizer of the diagonal on the Cartesian square, by [product](../2_groups/1_presentations.md#2_groups/1_presentations::lem::product). Apply [solvable_cost](../3_algebra/2_solvable.md#3_algebra/2_solvable::thm::solvable_cost) to its characteristic vector over $\mathbb F_2$ on that square, under the actual solvable permutation image. Return through the paired coset and project. This also imposes a constraint on a projected subgroup by intersecting there and using [cosets](../2_groups/1_presentations.md#2_groups/1_presentations::lem::cosets). One never enumerates the product of the lists.

2. **Cyclic equality.** Test equality of the two spans by ranks. By [units](2_lifts.md#5_positions/2_lifts::lem::units) this is equivalent to a correcting unit. To construct one solve $va=y$ linearly with $v=x\rho(g)$. The solutions form $a+I$ with $I=\{b:vb=0\}$ a right ideal. Since $vC=yC$, $aC+I=C$. Use [field_cost](../3_algebra/1_fields.md#3_algebra/1_fields::thm::field_cost) to compute the radical and the matrix factors. The column operations of [units](2_lifts.md#5_positions/2_lifts::lem::units) construct a unit in the residue of $a+I$, and linear equations lift the adjustment from the image of $I$ to $I$. Nilpotence gives invertibility. The same argument applies to $v,y$ in a quotient module, using the original $C$.

3. **Representatives.** Evaluate the action along membership programs, keeping the actual lift used. When a label is prescribed on a coset, move the target back by its representative. When two representatives are composed the scalar discrepancy is absorbed into the correction. At a merge use [cosets](../2_groups/1_presentations.md#2_groups/1_presentations::lem::cosets) on pieces known to form the entire solution coset. Recover a correcting unit on a returned label afresh, so a coherent choice of lifts on all labels is unnecessary. $\blacksquare$

---

<a id="5_positions/9_named::lem::stack"></a>`lem::stack` << [def::named](#5_positions/9_named::def::named)

**Lemma (Ordinary subspaces as cyclic spaces).**
A comparison of two $k$-dimensional subspaces for the projective action reduces to one cyclic comparison of charge $km$ with the same label group.

**Proof.**
Handle unequal ranks and zero rank directly. Stack a basis of each subspace on $k$ copies of $V$. Act by the same lift on each copy and use the full matrix algebra on the copies as $C$. Its action gives the entire $k$-fold sum of the corresponding subspace. Equality of these sums is precisely equality of the subspaces. A correcting unit only changes the basis, and the returned labels already give the entire ordinary transporter. $\blacksquare$

---

## Additive charges for irreducible calls

<a id="5_positions/9_named::lem::affine"></a>`lem::affine` << [def::named](#5_positions/9_named::def::named), [3_algebra/4_affine::def::affine_action](../3_algebra/4_affine.md#3_algebra/4_affine::def::affine_action)

**Lemma (Affine comparisons).**
One genuine affine comparison of prime dimension $m$ reduces to ordinary subspace comparisons on simple projective modules of total charge at most $m$. Each such comparison is between lines for a genuine simple linear action. The other work is polynomial in the explicit data.

**Proof.**

1. **Simple factors.** Use prime coordinates and [simple_quotients](../3_algebra/4_affine.md#3_algebra/4_affine::lem::simple_quotients). On a current simple quotient remove translations by [translation_kernel](../3_algebra/4_affine.md#3_algebra/4_affine::lem::translation_kernel). If the affine action descends through the faithful linear image, test for a principal cocycle by linear equations on generators. A nonprincipal one is solved locally by [listed_image](../3_algebra/4_affine.md#3_algebra/4_affine::lem::listed_image), since the current subgroup is still a subgroup of the original product.

2. **A principal equation.** For $f(g)=v\bar g-v$ the equation $f(g)=w$ is genuine transport from $v$ to $v+w$. Check vectors equal to zero separately. Compare the two lines, then impose the actual scalar on the returned coset by [line](../3_algebra/2_solvable.md#3_algebra/2_solvable::lem::line). The charge is just the dimension of this quotient. Pull back with every kernel and continue in the remaining subspace. The used dimensions telescope even after restrictions of the group. $\blacksquare$

---

<a id="5_positions/9_named::lem::projection"></a>`lem::projection` << [def::named](#5_positions/9_named::def::named), [3_algebra/4_affine::def::affine_action](../3_algebra/4_affine.md#3_algebra/4_affine::def::affine_action)

**Lemma (Projection, intersection and a section).**
An ordinary subspace comparison of charge $km$ reduces to such comparisons on irreducible projective modules of total charge at most $km$ and polynomial other work. The calls arise either directly on subquotients with the current field or through [affine](#5_positions/9_named::lem::affine) in prime coordinates.

**Proof.**

1. **The two endpoints.** Work over a field $K$ in dimension $n$, so $m=[K:\mathbb F_p]n$. Test ranks first. At an irreducible module submit the given instance. Otherwise take a proper nonzero invariant subspace $B$ of dimension $\ell$ by [module_factors](../3_algebra/1_fields.md#3_algebra/1_fields::prop::module_factors) on the lift algebra. For the source $X$ put $k_2=\dim(X\cap B)$ and $k_1=k-k_2$. Check the same ranks for the target. Compare images in $V/B$ and then intersections with $B$, moving the target back and restricting to the previously returned subgroup.

2. **The remaining difference.** After alignment denote the common projection by $A$ and the common intersection by $T$. In the inverse image of $A$ modulo $T$ the two subspaces give sections with domain $A$ and kernel space $B/T$. In a chosen splitting write them as graphs of maps $A\to B/T$.

   A lift sends a section to a new section by first applying the inverse map on $A$, then the section, then the lift. Thus on differences the action is inverse on the input and direct on the output. The translation is the change of the chosen splitting. Common scalars cancel. Composition on sections makes this an actual affine action and every remaining solution is obtained by matching the two graphs.

3. **Cost.** The charges, divided by $[K:\mathbb F_p]$, sum to
   $$
       k_1(n-\ell)+k_2\ell+k_1(\ell-k_2)
                =k_1n+k_2(\ell-k_1)\le(k_1+k_2)n .
   $$
   Use [affine](#5_positions/9_named::lem::affine) for the last term. The direct branches split the ambient dimension additively. The affine branches send only simple line comparisons. This proves termination, the sum bound and a polynomial count of all intermediate calculations, including rank-zero tests. $\blacksquare$

---

## One radical layer of the correcting algebra

<a id="5_positions/9_named::def::fiber"></a>`def::fiber` << [def::named](#5_positions/9_named::def::named)

**Definition (Aligned fiber).**
Let $J=\operatorname{rad} C$ and $V_i=VJ^i$ with $V_0=V$. Work successively modulo $V_i$, beginning with no constraint. At a current step keep the group $H_0$ of labels preserving $x$ up to a $C$-unit modulo $V_i$. Translate the full target back by the preceding label and its correcting unit so that it agrees with $x$ there. In $V/V_{i+1}$ put $B=V_i/V_{i+1}$. The task on this step is transport in $x+B$, with $BJ=0$.

A corrected action above $g\in H_0$ is $\rho(g)c_g$ with $c_g\in C^\times$ and $x\rho(g)c_g\equiv x\bmod V_i$. Keep the label with the matrix. All these pairs form a group, as scalar discrepancies are absorbed by units. Over the identity the corrections are exactly the units in $1+I$ for the right ideal
$$
                      I=\{a\in C:xa\in V_i\}.
$$
For each fixed label the corrections form a coset of these pure corrections. Use [operations](#5_positions/9_named::lem::operations) on generators whenever a corrected action is needed.

---

<a id="5_positions/9_named::lem::offset"></a>`lem::offset` << [def::fiber](#5_positions/9_named::def::fiber)

**Lemma (The translations and the pure corrections).**
Let $W_0$ be the image of $x(I\cap J)$ in $B$ and put $\bar C=C/J$, $\bar I=(I+J)/J$, $\bar B=B/W_0$. One can choose affine coordinates on the resulting fiber in which the pure corrections act by right multiplication by the units in $1+\bar I$. For each corrected label the affine offset in these coordinates is fixed by every pure correction. Matching modulo $W_0$ suffices.

**Proof.**

1. **Translations.** Since $\rho(g)$ commutes with $C$ and preserves the flag, the congruence defining $c_g$ gives $c_gI=I$. In detail $a\in I$ implies $x\rho(g)c_ga\in V_i$, hence $xc_ga\in V_i$, and the inclusion is equality by dimension. The subspace $W_0$ is a right submodule. The pure units $1+a$ for $a\in I\cap J$ act by all translations in $W_0$ since $BJ=0$.

   The uncorrected map $\rho(g)$ preserves $W_0$ as well. For $a\in I\cap J$ we have
   $$
               xa\rho(g)=(x\rho(g)c_g)c_g^{-1}a
                             \equiv xc_g^{-1}a\pmod {V_{i+1}} .
   $$
   Here $c_g^{-1}a\in I\cap J$. Thus the quotient action is defined and any remaining difference there lifted back to $W_0$ can be corrected by a pure translation.

2. **A new origin.** The rule $\bar a\mapsto xa\bmod W_0$ on $\bar I$ is a well-defined right $\bar C$-module map, taking the grade residue for $a\in I$. Extend it to $\bar C$ by a module complement, or solve the resulting consistent linear equations. Let $u$ be the extended value at $1$. Use $z=b+W_0+u$ for the point $x+b$. A pure correction $1+a$ used to translate by $xa=u\bar a$ in the quotient, so now it acts linearly by $1+\bar a$. Every allowed residual unit lifts since every preimage unit modulo the radical is invertible.

   The linear part for a general label is $\rho(g)$ followed by $\bar c_g$. The pure corrections are the kernel of the label map, hence normal. They fix the new zero and therefore all its images. These images are precisely the offsets. $\blacksquare$

---

<a id="5_positions/9_named::lem::columns"></a>`lem::columns` << [def::fiber](#5_positions/9_named::def::fiber), [3_algebra/4_affine::def::affine_action](../3_algebra/4_affine.md#3_algebra/4_affine::def::affine_action)

**Lemma (Comparison in a matrix block).**
In a simple block $\operatorname{Mat}_e(K)$ of $\bar C$ write the corresponding part of $\bar B$ as arrays of size $z$ by $e$ over $K$. The comparison in this part reduces to an ordinary subspace and a genuine affine comparison, of combined charge at most $ze[K:\mathbb F_p]$. One of the two comparisons may be absent.

**Proof.**

1. **Coordinates.** By right multiplication with matrix units the component of $\bar I$ consists of matrices with columns in a fixed space. Choose it to be the first $k$ coordinates. Matrix units also identify the component of $\bar B$ with the stated arrays by transporting a basis in the first column. The pure units are the independent matrices
   $$
            \begin{pmatrix}A&D\\0&1\end{pmatrix},
            \qquad A\in\operatorname{GL}_k(K),\quad
            D\in\operatorname{Mat}_{k,e-k}(K).
   $$
   The matrix $\bar c_g$ is upper block triangular with lower-right block $E_g$ invertible, since $c_g I=I$. The commuting $\rho(g)$ acts by left multiplication by a $K$-linear $L_g$. These left matrices compose in reverse order for the right action, up to scalars.

2. **The fixed offsets.** Write an array as $[U,V']$. The common pure fixed space consists of arrays $[0,V']$, except when $k=e=1$ and $|K|=2$. Indeed if $0<k<e$ vary $D$, if $k=e\ge2$ use elementary column additions, and for one column over a larger field use a nonidentity scalar. For $k=0$ the assertion gives the whole space. In the binary exception the pure group is trivial. Compare the single column by the genuine affine action at charge $z$.

   Otherwise by [offset](#5_positions/9_named::lem::offset) all outputs at label $g$, as corrections vary, are
   $$
        [\,L_g U A',\quad L_g V'E_g+L_g U D'+f_g\,],
   $$
   with arbitrary invertible $A'$ and arbitrary $D'$ of the displayed sizes. Here $[0,f_g]$ is the offset from a single chosen correction. Postcomposing with a pure unit gives all choices, including independently of any choices in other blocks.

3. **The two tests.** First compare the column spans of the first arrays by the projective subspace calculation. Matrices with the same column span and column count differ by invertible column operations, by matching bases of kernels and complements. After alignment let $S$ be the common column span of dimension $j$. The current group preserves $S$. The free $D'$ gives precisely all arrays of columns from $S$. The remaining comparison is therefore on $(K^z/S)^{e-k}$ by
   $$
                   [V']\ \longmapsto\ [L_gV'E_g+f_g].
   $$
   This is independent of the chosen correction and composes, since these classes parametrize the pure orbits with the given first span. It is an actual affine action. The charges in units of $[K:\mathbb F_p]$ satisfy
   $$
                       zj+(z-j)(e-k)\le ze
   $$
   because $j\le k$. The formulas include empty blocks and rank zero. $\blacksquare$

---

<a id="5_positions/9_named::thm::dimension"></a>`thm::dimension` << [def::named](#5_positions/9_named::def::named), [def::fiber](#5_positions/9_named::def::fiber)

**Theorem (Reduction preserving total prime dimension).**
For a cyclic comparison of prime dimension $m$, one can request ordinary subspace comparisons on irreducible projective modules under subgroups of the same label group. Their charges sum to at most $m$. The remaining work and the length of each intermediate representation are polynomial in the explicit data.

**Proof.**

1. **One grade.** Compute the radical, simple blocks and flags by [field_cost](../3_algebra/1_fields.md#3_algebra/1_fields::thm::field_cost). At the step of [fiber](#5_positions/9_named::def::fiber) use [offset](#5_positions/9_named::lem::offset) and process the blocks of [columns](#5_positions/9_named::lem::columns) successively. Translate the target by a corrected inverse of each representative and retain the source stabilizer on labels. The pure choices are independent in the different blocks by the central idempotents. A solution modulo the translations consequently lifts to the whole grade. Recompute units for the new source generators and the representative modulo $V_{i+1}$ by [operations](#5_positions/9_named::lem::operations). This gives the next step even when $\bar B=0$.

2. **Sum.** Apply [projection](#5_positions/9_named::lem::projection) and [affine](#5_positions/9_named::lem::affine) to the two tests in each block. The block charges sum to at most $\dim_{\mathbb F_p}\bar B\le\dim_{\mathbb F_p} B$. Adding the grades gives $m$. Flag lengths, numbers of blocks and all positive charges are polynomial in the initial dimensions, and zero-dimensional operations require no requests. Compress every subgroup on the initial domains and evaluate only the generator actions in the next bases. The final unit is recovered on the original module by [operations](#5_positions/9_named::lem::operations). $\blacksquare$
