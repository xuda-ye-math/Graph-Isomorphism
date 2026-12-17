---
namespace: 4_tables/3_chains
imports:
  - ../2_groups/5_compact.md
  - ../3_algebra/3_models.md
---

# Refining a coset action of a listed simple group

A listed group can be much larger than a polynomial in its smallest permutation degree. When a simple factor acts transitively on a set of rows, we replace the rows by a tree of cosets. The total number of leaves is controlled by the number of rows. The number of children at any vertex is controlled by the smallest degree. Both estimates are needed.

<a id="4_tables/3_chains::def::chain"></a>`def::chain` << [2_groups/5_compact::def::minimum](../2_groups/5_compact.md#2_groups/5_compact::def::minimum)

**Definition (Refinement).**
For a subgroup $V$ of index $\ell$ in a nonabelian simple group $T$, a refinement is a chain
$$
           T=T_0>T_1>\cdots>T_f=B,\qquad B\le V .
$$
Level $i$ consists of the right cosets of $T_i$, with edges given by inclusion between consecutive levels. Each leaf $Bg$ maps to $Vg$. The tree has $[T:B]$ leaves and branching numbers $[T_i:T_{i+1}]$. The map on leaves is equivariant and onto. There is no requirement that $V$ be a term in the chain.

---

<a id="4_tables/3_chains::lem::large"></a>`lem::large` << [3_algebra/3_models::def::classical](../3_algebra/3_models.md#3_algebra/3_models::def::classical)

**Lemma (Large irreducible subgroups).**
Use the matrix group $G$ of a large classical model with dimension $h\ge32$, parameter $q$ and matrix field of size $Q$. Suppose $H\le G$ is irreducible and its projective image is proper. Either $[G:H]\ge q^{c h^2}$ for an absolute $c>0$, or $G$ is symplectic in even characteristic and $H$ preserves a quadratic form with the given alternating polar form. In the latter case one can pass from $G$ to the derived group of that orthogonal group at index $q^{O(h)}$.

**Proof.**

1. **Orders.** The base-$q$ logarithms of the full general linear, unitary, symplectic and orthogonal orders in dimension $j$ are, respectively,
   $$
         j^2+O(1),\quad j^2+O(1),\quad
         j(j+1)/2+O(1),\quad j(j-1)/2+O(1).
   $$
   Use the classical order formulas in [AB](../references.md#references::ref::AB). The factors $1\pm q^{-i}$ in the products are bounded in product above and away from zero since $\sum_i2^{-i}$ converges. For unitary groups use the parameter $q$, even though $Q=q^2$. Determinants and scalar quotients cost $O(1)$ in these logarithms. The orthogonal derived group has bounded index in the full isometry group in the indicated range. Write $c_G=1$ in the first two cases and $c_G=1/2$ otherwise.

2. **Classification at large dimension.** Take the full preimage $M$ of a maximal proper subgroup of the projective group containing the image of $H$. It is irreducible. If its projective order cubed is smaller than the projective group order, the index estimate follows from the preceding estimates. Otherwise [AB](../references.md#references::ref::AB) excludes the almost simple irreducible alternatives. For clarity, after deleting subspace stabilizers and relaxing parameter restrictions, its geometric lists at $h\ge32$ have the following possibilities.

   - **Linear.** Two or three equal summands, an extension field or subfield of degree two or three, or a nondegenerate form.
   - **Unitary.** Two or three equal nondegenerate parts, $\operatorname{GL}_{h/2}(q^2)$, $\operatorname{GU}_{h/3}(q^3)$, a unitary subfield of index three, or symplectic or orthogonal type over $\mathbb F_q$.
   - **Symplectic.** Two or three equal symplectic parts, $\operatorname{GL}_{h/2}(q)$, a symplectic extension of degree two or three, $\operatorname{GU}_{h/2}(q)$, a quadratic subfield, or an additional form.
   - **Orthogonal.** Two equal orthogonal parts, $\operatorname{GL}_{h/2}(q)$, an orthogonal extension of degree two, $\operatorname{GU}_{h/2}(q)$ or a quadratic subfield.

   Outside the extra symplectic form case these give $\log_q|M|\le c_Gh^2/2+O(h)$. For a splitting into $j$ parts use $j$ orders in dimension $h/j$ and a factor $j!$. For an extension replace $h$ by $h/j$ and $q$ by $q^j$. For a subfield use $q^{1/j}$. On paired singular halves one map determines the other. In linear type the unitary parameter is $\sqrt q$ when this alternative occurs. Multipliers, possible interchanges, scalars and field automorphisms cost $O(1)$ in the base-$q$ logarithm since the number of parts and the extension degrees are bounded.

3. **An additional form.** Let $F$ be the alternating form in the symplectic case. Write the additional pairing, using the polar form for a quadratic form, as $F(Ax,y)$ with $A$ an invertible linear or semilinear operator. Here the twist, if any, is in the first argument. Every member of $M$ conjugates $A$ to a scalar multiple of itself. If $A$ is scalar linear, the only new restriction is a quadratic refinement in even characteristic. Rescale its polar form to $F$. Its multiplier is now one, as $F$ is preserved. By the order estimates the index of its orthogonal group and that of the derived subgroup are both $q^{h+O(1)}$.

   Otherwise choose $k=\lfloor h/4\rfloor$ vectors $v_i$ so the $2k$ vectors $v_i,Av_i$ are independent. Indeed if the process stops early with span $D$, then $Av\in D+\langle v\rangle$ for every $v$ outside $D$.

   Apply this to $v+d$ as well for each $d\in D$ and intersect over $v$ to get $AD\subseteq D$. The induced semilinear operator on the quotient preserves every line. Testing basis vectors, their sums and sums with arbitrary coefficients gives a scalar and trivial field twist. Then $A-\lambda I$ has rank at most $\dim D<h/2$ for some $\lambda$. Its eigenspace of dimension greater than $h/2$ is unique and $M$-invariant, contradicting irreducibility unless $A$ is scalar.

   The images of the $v_i$ and one multiplier specify the images of all $2k$ vectors. After $j$ independent images are given, the pairing equations impose $j$ independent linear conditions on the next. Thus
   $$
         \log_q|M|\le hk+1+(h-2k)(h-2k+1)/2
                      \le 3h^2/8+O(h).
   $$
   This also gives a gap in the quadratic coefficient.

4. **Uniformity.** For all sufficiently large $h$ the gaps give the asserted absolute $c$. For the remaining bounded $h\ge32$, the projective image is proper. The index is at least the least proper index of the simple group, whose logarithm is $\Omega(h\log Q)$ by [hyperbolic](../3_algebra/3_models.md#3_algebra/3_models::lem::hyperbolic). Decrease $c$ on this bounded range. $\blacksquare$

---

<a id="4_tables/3_chains::lem::subspace"></a>`lem::subspace` << [3_algebra/3_models::def::classical](../3_algebra/3_models.md#3_algebra/3_models::def::classical)

**Lemma (A reducible subgroup).**
In the same models with $h\ge32$, a subgroup $H$ preserving a proper nonzero subspace is contained in a subgroup $M<G$ with the following property. By steps of index at most $Q^{O(h)}$ we can reach $U\le M$ with
$$
                    [G:U]\le[G:M]^C .
$$
Here $U$ is trivial or a smaller classical matrix group on a complement. The constant $C$ is absolute.

**Proof.**

1. **Choice of space.** In linear type pass to the annihilator in the dual if necessary to get dimension $1\le a\le h/2$. The stabilizer $M$ has index at least $q^{a(h-a)}$ by taking graphs of maps to a complement. A shear giving such a graph has determinant one. Fix a basis of the space and the dual basis covectors of its summand, successively. We reach the smaller special linear group, at total index at most $Q^{2ah}$.

   In the other types take the orthogonal complement if necessary. Use the polar pairing for a quadratic form. If the restriction to the space is degenerate, take its radical. This is totally isotropic in the alternating and Hermitian cases and totally singular for a quadratic form in odd characteristic. In even characteristic the square root of the quadratic form on this radical is a linear functional. Take its kernel if nonzero. The remaining possibility is a nonsingular line for a quadratic form in even characteristic. Write $a\le h/2$ for the resulting dimension and $M$ for its stabilizer.

2. **Index of the space.** We show $[G:M]\ge q^{c'ah}$. For a nondegenerate restriction the stabilizer embeds into the product of the isometry groups on the two summands. The order formulas in [large](#4_tables/3_chains::lem::large) give a loss $2c_G a(h-a)-O(1)$ in the base-$q$ logarithm.

   For a totally isotropic or singular space extend its basis to one side of $l\ge(h-2)/2$ hyperbolic pairs. To split off a pair choose a partner with pairing one and change it by the first vector to give zero norm. The required equation is linear for a quadratic form and a surjective trace equation for a Hermitian form. Work in the perpendicular complement after clearing the other basis vectors. The residual Witt dimensions are those of [hyperbolic](../3_algebra/3_models.md#3_algebra/3_models::lem::hyperbolic).

   Equivalently a nonsingular residual space of dimension at least three admits a singular vector in quadratic type over a finite field. For odd $q$ diagonalize and intersect two translates of scaled sets of squares, each of size $(q+1)/2$. For even $q$ two nonsingular paired planes each represent every field element by scaling, so together represent zero nontrivially. For a Hermitian space use surjectivity of the norm on two orthogonal lines.

   Acting by the general linear group on the $l$-space and contragrediently on its partner gives $q^{a(l-a)}$ graphs of maps into the final $l-a$ coordinates. Shears from the first $a$ vectors into their partners give $q^{a(a-1)/2}$ more choices in a separate family. Use zero-diagonal skew-symmetric matrices over $\mathbb F_q$ for Hermitian and quadratic forms, and symmetric ones for alternating forms. Substitution in the paired forms verifies the assertion. The maximum of the two exponents is $\Omega(ah)$. Passing from full isometries to $G$ costs only $O(1)$ logarithmic units.

   For the exceptional line scale $v$ to quadratic value one. Choose a singular $w$ with polar pairing $F(v,w)=1$. Singular vectors span since a vector in the anisotropic complement can be made singular by adding a vector of prescribed value from a hyperbolic plane. For singular $u$ orthogonal to this plane $\langle v,w\rangle$, fix $w$, send $v$ to $v+u$ and each complementary $x$ to $x+F(x,u)w$.

   This preserves the form by expansion. The complement contains a totally singular space of dimension at least $(h-4)/2$. Distinct $u$ give distinct lines. The bounded index of the derived group therefore leaves the required lower bound. In every case $M$ is proper, since these changes of space are possible in the special or derived group. For bounded $h$ one can also use the least index bound of [hyperbolic](../3_algebra/3_models.md#3_algebra/3_models::lem::hyperbolic), since $M$ contains the scalars of $G$.

3. **Descending by vectors.** Take the nondegenerate space itself, the paired hull of dimension $2a$ in the singular case, or the two-plane in the exceptional line case. Fix its basis one vector at a time. These steps have indices at most $Q^h$. The resulting group on the complement lies between the full isometry group and its special or derived subgroup.

   In orthogonal type, commutators on the complement extend by the identity to commutators on the whole space. If the complementary dimension is at least 16, pass to this smaller matrix model at index $q^{O(1)}$. Otherwise finish by fixing its basis. The total index is $q^{O(ah)}$, proving the claim. $\blacksquare$

---

<a id="4_tables/3_chains::thm::chain"></a>`thm::chain` << [def::chain](#4_tables/3_chains::def::chain), [3_algebra/3_models::def::classical](../3_algebra/3_models.md#3_algebra/3_models::def::classical), [2_groups/5_compact::def::minimum](../2_groups/5_compact.md#2_groups/5_compact::def::minimum)

**Theorem (Small steps in a coset tree).**
Let $T$ be a listed nonabelian simple group outside the alternating family $A_j$ with $j\ge7$. There is an absolute $C$ such that for each $V\le T$ of index $\ell$ we can construct a refinement with
$$
              [T:B]\le\ell^C,\qquad [T_i:T_{i+1}]\le\mu(T)^C
$$
in deterministic time polynomial in the table size.

**Proof.**

Use [models](../3_algebra/3_models.md#3_algebra/3_models::prop::models). In its small-order case go directly to $V$. In the other case start in the natural matrix group with the preimage of $V$. In a current group $G$ let $H$ be the required subgroup and $t=[G:H]$. If the projective image is the whole group, take the step to $H$ of index bounded by the scalar order. If the dimension is below 32 take one step to $H$ as well. For $H=G$ no step is needed.

In the reducible case use [subspace](#4_tables/3_chains::lem::subspace). In the symplectic exception of [large](#4_tables/3_chains::lem::large) take $M$ to be the orthogonal group and $U$ its derived group. Again $[G:U]\le[G:M]^{O(1)}$. In both cases continue inside $U$ with $H\cap U$. The injection of coset sets gives
$$
               [U:H\cap U]\le [M:H]=t/[G:M].
$$
This is why $H$ need not lie in $U$. The orthogonal step preserves dimension but changes type, and every other continuation decreases dimension. In the remaining irreducible case [large](#4_tables/3_chains::lem::large) allows fixing a full basis to reach the identity. This costs at most $Q^{h^2}\le t^{O(1)}$ in total, with each step at most $Q^h$.

Induction on the dimension, treating orthogonal groups before symplectic groups of the same dimension, bounds the total index by $t^C$. Indeed a cost $[G:M]^C$ followed by $(t/[G:M])^C$ suffices with a common $C$. The field does not grow. Each step is bounded by $Q^{O(h_{\rm initial})}\le\mu(T)^{O(1)}$ by [hyperbolic](../3_algebra/3_models.md#3_algebra/3_models::lem::hyperbolic). Project the whole chain to $T$, removing repetitions. The last subgroup lies in $V$ and projection cannot increase the indices.

To find the cases, list subspaces using spanning matrices and quadratic refinements by coefficients, checking invariance directly. Construct the complements and subgroup lists by the same enumeration, taking commutator closure when necessary. There is no need to find a maximal subgroup. All enumerations cost $Q^{O(h_{\rm initial}^2)}=|T|^{O(1)}$ and the number of recursive steps is linear in the initial dimension. The tree has at most $2\ell^C$ vertices since every proper step branches at least twice. $\blacksquare$
