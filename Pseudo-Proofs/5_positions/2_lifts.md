---
namespace: 5_positions/2_lifts
imports:
  - ../2_groups/2_sections.md
  - ../3_algebra/1_fields.md
  - 1_support.md
---

# Separation modulo algebra units

For a perfect subgroup supported on a small set of positions, test the subgroups fixing that set and a few extra positions. A permutation argument separates the orbits. Passing to the radical filtration extends this separation to lifts that are defined up to algebra units.

## Separation on permutation orbits

<a id="5_positions/2_lifts::def::tests"></a>`def::tests` << [5_positions/1_support::def::slots](1_support.md#5_positions/1_support::def::slots)

**Definition (Test subgroups).**
Let $P$ be a subgroup of a product with position permutations on a set $B$ of at most $s$ positions, $s\ge1$. For $I\subseteq B$ let $L_I\le P$ fix every position of $I$ trivially, including its local group element. Write $P_{(J)}$ for the pointwise stabilizer of the positions of $J$, with no condition on local maps. For a given $I$ use the following family, with $p$ from [cubic](../2_groups/2_sections.md#2_groups/2_sections::thm::cubic).

$$
 \begin{aligned}
 L(I,U_0,J)&=L_{I\cup U_0}\cap P_{(J)},\\
 U_0,J&\subseteq B,\qquad |U_0|\le 1,\qquad |J|\le p(s).
 \end{aligned}
$$

Overlaps are allowed. The test with both extra sets empty is $L_I$. The groups need not be normal in $P$. Only $I$ and $U_0$ incur a charge for a local map.

---

<a id="5_positions/2_lifts::lem::slot_points"></a>`lem::slot_points` << [def::tests](#5_positions/2_lifts::def::tests)

**Lemma (A test on a simple quotient).**
If a subgroup $Y$ on these positions maps onto a nonabelian simple group $T$, then for one allowed pair $U_0,J$ the subgroup $Y\cap L(\varnothing,U_0,J)$ has proper image in $T$.

**Proof.**

Write $f$ for the map and let $V$ be the kernel of the position permutations in $Y$. If $f(V)=1$, take $U_0=\varnothing$ and use [cubic](../2_groups/2_sections.md#2_groups/2_sections::thm::cubic) on the permutation image to choose $J$.

Otherwise $f(V)=T$. The map on $V$ factors through one local coordinate by [normal_images](../2_groups/2_sections.md#2_groups/2_sections::lem::normal_images). Take $U_0$ to consist of that coordinate and $J=\varnothing$. Let $D$ be the group in $Y$ fixing that position trivially. It is normal in the setwise stabilizer of that position, which contains $V$. Thus $[D,V]\le D\cap V\le\ker f$. This makes $f(D)$ centralize $T$, hence be trivial. $\blacksquare$

---

<a id="5_positions/2_lifts::lem::commuting_orbits"></a>`lem::commuting_orbits`

**Lemma (Orbits of two commuting subgroups).**
Let $K,L\le P$ commute elementwise, with $K$ perfect. Let $\mathcal L$ consist of subgroups of $L$, including $L$ itself. Suppose that whenever $Y\le L$ maps onto a nonabelian simple $T$, some $L'\in\mathcal L$ makes the image of $Y\cap L'$ proper in $T$ under that map.

In any $P$-set, if $\lambda^K\subseteq\lambda^{L'}$ for every $L'\in\mathcal L$, then $K$ fixes $\lambda$.

**Proof.**

1. **The two projections.** Let the **external** product $K\times L$ act by $(u,l)\mapsto ul$. This is a homomorphism even if the two subgroups intersect. The stabilizer $H$ of $\lambda$ projects onto $K$ by the test $L'=L$. Write $Y$ for its other projection. The subgroup $K_0=\{u:(u,1)\in H\}$ is normal in $K$, by surjectivity of the first projection.

2. **A quotient detected by a test.** If $K_0<K$, take a simple quotient $T$ of $K/K_0$. It is nonabelian by perfection. For $l\in Y$ choose $(u,l)\in H$ and map $l$ to the image of $u$ in $T$. The choice is immaterial since two such first coordinates differ by a member of $K_0$. The map is a surjective homomorphism.

   For every $L'$ and $u\in K$ the orbit inclusion gives $l\in L'$ with $\lambda^u=\lambda^l$. Hence $(u,l^{-1})\in H$. Thus $Y\cap L'$ still maps onto $T$ for every test, a contradiction. This proves $K_0=K$. $\blacksquare$

---

<a id="5_positions/2_lifts::lem::orbits"></a>`lem::orbits` << [def::tests](#5_positions/2_lifts::def::tests), [5_positions/1_support::def::slots](1_support.md#5_positions/1_support::def::slots)

**Lemma (Separating a perfect orbit).**
Let $K\le P$ be perfect and supported on $I$. In any action of $P$, if $\lambda^K\subseteq\lambda^{L(I,U_0,J)}$ for every indicated test, then $\lambda^K=\{\lambda\}$.

**Proof.**

The subgroups $K,L_I$ commute by disjoint supports. The tests include $L_I$ itself. For $Y\le L_I$, the intersection with $L(I,U_0,J)$ equals that with $L(\varnothing,U_0,J)$. Thus [slot_points](#5_positions/2_lifts::lem::slot_points) verifies the simple quotient hypothesis of [commuting_orbits](#5_positions/2_lifts::lem::commuting_orbits). $\blacksquare$

---

## Separation on a module

<a id="5_positions/2_lifts::def::lifts"></a>`def::lifts` << [def::tests](#5_positions/2_lifts::def::tests)

**Definition (Lifts modulo algebra units).**
Let $F$ be a finite field, $U$ an $F$-space and $A\le\operatorname{End}_F(U)$ a unital subalgebra. Suppose matrices $s(g)$ for $g\in P$ satisfy
$$
 s(1)=1,\qquad s(g)^{-1}A s(g)=A,\qquad
               s(g)s(h)\in s(gh)A^\times .
$$
For $L\le P$ put $D_L=\sum_{l\in L} s(l)A$. This is a unital subalgebra containing $A$ by the product rule. Conjugation by $s(g)$ in the right-action convention sends $D_L$ to $D_{g^{-1}Lg}$. Units are exactly the invertible matrices in each unital subalgebra by Cayley–Hamilton.

---

<a id="5_positions/2_lifts::lem::units"></a>`lem::units`

**Lemma (Unit lifting and cyclic submodules).**
For a finite-dimensional unital algebra $C$ over a field the following hold.

1. If $J$ is a right ideal and $aC+J=C$, then $a+J$ contains a unit. In particular units lift under surjective algebra maps.
2. For vectors $v,w$ in a right $C$-module, $vC=wC$ if and only if $vC^\times=wC^\times$.

**Proof.**

1. **Lifting.** Reduce modulo the Jacobson radical, which is nilpotent. The quotient is a product of matrix rings over division rings. In one block a right ideal consists of matrices with columns in a fixed column subspace. Indeed multiplication by matrix units copies each column to any chosen position. The columns of the image of $a$ span the quotient by that subspace.

   Use invertible column operations to place a quotient basis first and quotient zeros last. Adjust the last columns by members of the subspace to make a basis there. Undo the column operations. This gives an invertible element in the required additive coset for every block. Lift the adjustment from the ideal. Invertibility modulo a nilpotent ideal implies invertibility by a finite geometric series. For the surjection use its kernel as $J$.

   To check the first adjustment, after the column operation each of the last columns already belongs to the specified subspace. Replace those columns with a chosen basis of it. Their differences still lie in the subspace, and right multiplication by the inverse column operation keeps the adjustment in the right ideal. Thus the result belongs to the original additive coset.

2. **Cyclic submodules.** Equality of cyclic submodules gives $w=va$ and $v=wb$ for some $a,b\in C$. Thus $1-ab$ is in the right annihilator $J$ of $v$ and $aC+J=C$. Part 1 replaces $a$ by a unit without changing $va$. Conversely, if $w=vu$ for a unit $u$, then $wC=vuC=vC$. $\blacksquare$

---

<a id="5_positions/2_lifts::lem::unit_test"></a>`lem::unit_test` << [3_algebra/1_fields::def::field_data](../3_algebra/1_fields.md#3_algebra/1_fields::def::field_data)

**Lemma (Subspace isomorphism by an algebra unit).**
Given a unital $C\le\operatorname{End}_F(X)$ and subspaces $U,U'\le X\otimes W$, one can find $b\in C^\times$ with $U(b\otimes1)=U'$ or decide that none exists, using linear equations and one module isomorphism test.

**Proof.**

1. **Two copies.** Form $E\le\operatorname{Mat}_2(C)$ preserving $U\oplus U'$ under the two-copy action with identity on $W$. Linear equations suffice and the two coordinate idempotents $e_1,e_2$ lie in $E$. Test whether $e_1E$ and $e_2E$ are isomorphic right modules over $E$, by [module_isomorphism](../3_algebra/1_fields.md#3_algebra/1_fields::lem::module_isomorphism).

2. **Inverse maps.** A right $E$-module map $e_1E\to e_2E$ is determined by the image $c$ of $e_1$. The relations $e_2c=c=ce_1$ place it in $e_2Ee_1$, and the map is left multiplication by $c$. In the same way an inverse map gives $d\in e_1Ee_2$. The two composites give $cd=e_2$ and $dc=e_1$. In block form they read

   $$
             c=\begin{pmatrix}0&0\\ a&0\end{pmatrix},
             \qquad d=\begin{pmatrix}0&b\\0&0\end{pmatrix},
             \qquad ab=ba=1.
   $$

   On row vectors the upper-right block $b$ carries $U$ into $U'$ with the identity on $W$. The lower-left block $a$ carries $U'$ back. Thus $b$ is the desired unit and the image is all of $U'$. Conversely a unit giving equality and its inverse yield these two matrices in $E$ and the module isomorphism. $\blacksquare$

---

<a id="5_positions/2_lifts::lem::commuting_lifts"></a>`lem::commuting_lifts` << [def::lifts](#5_positions/2_lifts::def::lifts)

**Lemma (Separation for commuting tests).**
Use the lifts $s$ modulo $A^\times$ on $U$. Let $K,L,\mathcal L$ satisfy the group hypotheses of [commuting_orbits](#5_positions/2_lifts::lem::commuting_orbits) inside $P$. If $s(K)\subseteq D_{L'}$ for every $L'\in\mathcal L$, then $s(K)\subseteq A^\times$. The module $U$ need not be completely reducible.

**Proof.**

1. **Radical filtration.** Extend scalars to an algebraic closure $k$. Write $A_k=k\otimes_F A$ and $U_k=k\otimes_F U$. Let $J_0$ be the Jacobson radical of $A_k$. Each lift preserves the filtration by $U_k J_0^q$ since it normalizes $A_k$. On the associated graded space

   $$
                 M=\bigoplus_{q\ge0} U_k J_0^q/U_k J_0^{q+1}
   $$

   the kernel ideal of $A_k$ contains $J_0$ and is nilpotent since products of enough filtration-lowering maps vanish. Thus the kernel is exactly $J_0$. By the structure of a semisimple algebra over $k$, for nonzero spaces $X_\lambda,Z_\lambda$ we have

   $$
    M=\bigoplus_{\lambda\in\Lambda}X_\lambda\otimes Z_\lambda,\qquad
    \bar A=\bigoplus_{\lambda\in\Lambda}\operatorname{End}_k(X_\lambda)\otimes 1_{Z_\lambda}.
   $$

2. **Labels.** The lifts permute the displayed summands by conjugation on the primitive central idempotents. The action on labels factors through $P$ since the units of $\bar A$ preserve every summand. For $L'\in\mathcal L$ and $s(g)\in D_{L'}$ the image of the $\lambda$-summand is inside the sum of those indexed by $\lambda^{L'}$. Thus $\lambda^g\in\lambda^{L'}$. By [commuting_orbits](#5_positions/2_lifts::lem::commuting_orbits), $K$ fixes every label.

   The argument uses the entire family of tests. For any one of them the expression $s(u)=\sum_{l\in L'}s(l)a_l$ sends the $\lambda$-summand into the sum over $\lambda^{L'}$ because $a_l$ preserves every summand. The actual image under $s(u)$ is a nonzero summand. Hence $\lambda^K\subseteq\lambda^{L'}$ for every such $L'$, precisely the orbit condition. Only after proving fixation do we restrict individual maps of $K$ to a single summand.

3. **Multiplicity spaces.** Fix one label and suppress it. For $g\in P_\lambda$, the lift on its summand is a tensor $c_g\otimes d_g$ of invertible maps. Indeed the induced matrix algebra automorphism on $X$ is inner, as is seen by transporting matrix units to a new basis. After removing it the map commutes with the full matrix algebra on $X$ and acts on $Z$ alone. The class $[d_g]$ in $\operatorname{PGL}(Z)$ defines a homomorphism on $P_\lambda$ by the lift rule.

   If $l\in L\cap P_\lambda$ and $u\in K$, they commute in $P$ by hypothesis. Hence $d_l,d_u$ commute up to a scalar. For fixed $l$ that scalar is a multiplicative character of $K$, since a scalar ambiguity in $d_ud_v$ cancels in a commutator. It is trivial by perfection.

   For $u\in K$, take the diagonal block at $\lambda$ in the expression of $s(u)$ in $D_L$. Only indices $l\in L\cap P_\lambda$ contribute, so $c_u\otimes d_u$ is a sum of terms $c\otimes d_l$. Every such term commutes with $1\otimes d_v$ for each $v\in K$. Consequently the $d_u$ commute pairwise. Their projective image of $K$ is abelian and therefore trivial. On every summand the lifts of $K$ thus act by units of $\bar A$.

4. **Lifting from the graded action.** For each $u\in K$ the preceding step puts its graded action in $\bar A^\times$. By [units](#5_positions/2_lifts::lem::units) this unit lifts to $a_u\in A_k^\times$. The element $s(u)a_u^{-1}$ normalizes $A_k$ and induces the identity on each graded piece.

   Within the normalizer of $A_k$, all elements acting trivially on the graded pieces form a subgroup. In a basis adapted to the filtration it consists of block unitriangular matrices, hence is solvable. The map $u\mapsto s(u)A_k^\times$ is a homomorphism by the lift rule. Its image equals a subgroup of the image of that solvable group, while also being perfect as an image of $K$. A solvable perfect group is trivial. Thus $s(u)\in A_k^\times$ for every $u\in K$.

   Finally, membership of a matrix in $A$ is a system of linear equations over $F$. An $F$-matrix belonging to $A_k$ already belongs to $A$, and its inverse is in $A$ by Cayley–Hamilton. This proves the assertion over the input field. $\blacksquare$

---

<a id="5_positions/2_lifts::thm::separate"></a>`thm::separate` << [def::tests](#5_positions/2_lifts::def::tests), [def::lifts](#5_positions/2_lifts::def::lifts), [5_positions/1_support::def::slots](1_support.md#5_positions/1_support::def::slots)

**Theorem (Algebraic separation).**
Suppose $K\le P$ is perfect, supported on $I$, and $s(K)\subseteq D_{L(I,U_0,J)}$ for every indicated test. Then $s(K)\subseteq A^\times$. The module $U$ need not be completely reducible.

**Proof.**

Apply [commuting_lifts](#5_positions/2_lifts::lem::commuting_lifts) to $L=L_I$ and the family of [tests](#5_positions/2_lifts::def::tests) at $I$. The simple quotient hypothesis follows from [slot_points](#5_positions/2_lifts::lem::slot_points) as in [orbits](#5_positions/2_lifts::lem::orbits). $\blacksquare$
