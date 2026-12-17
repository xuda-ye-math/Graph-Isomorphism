---
namespace: 2_groups/5_compact
imports:
  - 1_presentations.md
  - 2_sections.md
  - 3_services.md
---

# Minimal indices and small faithful actions

We use a simple group's minimal index in two ways. Products of the indices measure simultaneous quotients of a transitive action. A single index also bounds a faithful domain for automorphisms, even when computations on the simple group use its full list of elements.

<a id="2_groups/5_compact::def::minimum"></a>`def::minimum`

**Definition (Minimal index).**
For a nonabelian finite simple group $T$ let $\mu(T)$ be the least index of a proper subgroup. It equals the least degree of a faithful permutation action. The coset action of any proper subgroup is faithful by simplicity, and any faithful action has a nontrivial orbit.

---

<a id="2_groups/5_compact::lem::orbit_product"></a>`lem::orbit_product` << [def::minimum](#2_groups/5_compact::def::minimum)

**Lemma (Transitive source).**
If a transitive group $R\le S_a$ has a surjection $\psi$ onto a direct product of nonabelian simple groups $T_i$, then
$$
                           \prod_i\mu(T_i)\le a^2 .
$$
Repetitions are included.

**Proof.**

Induct on $a$, starting at one. Write $\psi_i$ for the component maps. Every normal subgroup of the product is a subproduct. Indeed commuting a nontrivial coordinate with elements in that coordinate gives a nontrivial normal subgroup of the single factor, hence the entire factor.

1. **Imprimitive case.** Choose a smallest nonsingleton block of size $b<a$. Its stabilizer induces a primitive group on it. With $D$ the kernel on the set of blocks, the factors absent from $\psi(D)$ are simultaneous quotients of the transitive block action. Their product of indices is at most $(a/b)^2$ by induction.

   For a block $\Delta$ let $K_\Delta$ be the kernel of $D$ on $\Delta$. For $i$ present in $\psi(D)$, the images $\psi_i(K_\Delta)$ either all vanish or all equal $T_i$, by normality in $D$ and conjugacy in $R$. The latter option is impossible. A left-associated commutator of the subgroups, using each block once, lies in their trivial intersection by normality in $D$. Its proposed image would be $T_i$ by perfection.

   In detail, $K_\Delta$ and $K_{\Delta'}$ are conjugate by any element sending $\Delta$ to $\Delta'$. Since $\psi_i$ is defined on $R$, this conjugacy preserves the alternative of trivial or full image in $T_i$. If all images were full, taking a commutator with the next kernel would preserve the image $[T_i,T_i]=T_i$. At the same time the resulting subgroup would lie in all kernels used so far. After the last block only the identity fixes every block pointwise.

   Thus $\psi(D)$ is a quotient of the action of $D$ on any one block. If nontrivial, this action is transitive as a nontrivial normal subgroup of the primitive block stabilizer image. Apply induction to get the remaining factor $b^2$.

   The same block works for every factor present in $\psi(D)$, so the **joint** map to their product factors through that block. Multiplying the costs of the two disjoint lists of factors gives $(a/b)^2 b^2=a^2$, including an empty list with product one.

2. **Primitive case with abelian socle.** Take a minimal nontrivial normal subgroup $M$. It is transitive. If abelian, it is elementary abelian and regular, and $\psi$ kills it. A point stabilizer therefore maps onto the entire product. It acts faithfully on $M$ by conjugation since a regular abelian group is its own permutation centralizer. The action is irreducible since an invariant subspace would be normal in $R$. Every nonzero vector orbit spans $M$, giving a faithful transitive action of the point stabilizer of degree at most $a-1$. Apply induction.

3. **Nonabelian minimal normal subgroup.** Write $M=S^u$ for $S$ simple and put $Z=C_R(M)$. If nontrivial, $Z$ is transitive by normality and semiregular since it centralizes $M$. Then it is regular. Also $M$ is regular by the same argument, and $Z$ is its full opposite regular group. It is minimal normal because no proper subgroup could act transitively.

   When $u=1$, the quotient by $MZ$ is solvable by solvability of the outer automorphism group, as used in [outer](2_sections.md#2_groups/2_sections::lem::outer). Hence $\psi(MZ)$ is the entire product. Each of $M,Z$ supplies at most one simple factor with minimal index at most $a$.

   When $u>1$ each $\psi_i$ kills $M$ and $Z$. A nontrivial image of either would be simple, whereas the map would be injective there by minimal normality. Conjugation on the $u$ simple factors of $M$ is transitive. Its kernel modulo $MZ$ embeds in $\operatorname{Out}(S)^u$, a solvable group. Thus $\psi$ factors through the transitive action on those factors.

   To see $u<a$, choose a prime $p$ dividing $|S|$. The group $M$ contains an elementary abelian group of rank $u$. On each orbit of this group the image is regular of order $p^{b_j}$, since a faithful abelian transitive action is regular. The simultaneous restriction to the orbits is injective, so $u\le\sum_j b_j$. From $b_j\le p^{b_j}/p$ we get $\sum_j b_j\le a/p<a$. Induction on the transitive action on the factors is therefore valid. $\blacksquare$

---

## The action used for equality tests

<a id="2_groups/5_compact::def::compact"></a>`def::compact` << [def::minimum](#2_groups/5_compact::def::minimum), [2_groups/3_services::def::sizes](3_services.md#2_groups/3_services::def::sizes)

**Definition (Two domains for one type).**
Keep $\Delta(T)$ for explicit calculations on a nonabelian simple group $T$. Use $Y(T)$ for a faithful action of $\operatorname{Aut}(T)$ as follows.

- For $T\simeq A_j$ with $j\ge7$, take the natural $j$ letters.
- Otherwise choose a subgroup of index $\mu(T)$ and take its orbit as a subgroup under $\operatorname{Aut}(T)$.

Choose one model for each type and identify all copies with it. The domain $Y(T)$ will be used to impose equality of maps by faithful permutation actions. A label which is an element of $T$ can still be evaluated on $\Delta(T)$.

---

<a id="2_groups/5_compact::lem::small_action"></a>`lem::small_action` << [def::minimum](#2_groups/5_compact::def::minimum), [def::compact](#2_groups/5_compact::def::compact), [2_groups/1_presentations::def::composition](1_presentations.md#2_groups/1_presentations::def::composition), [2_groups/3_services::def::sizes](3_services.md#2_groups/3_services::def::sizes)

**Lemma (Compact automorphism action).**
The action on $Y(T)$ is faithful and
$$
  |Y(T)|\le 3\mu(T)\log\mu(T),\qquad
  |\operatorname{Out}(T)|\le 3\log\mu(T).
$$
For a simple section of a group in $\Gamma_d$, one has $\mu(T)\le d$. The model and the permutations for specified automorphisms can be computed in $(\mathfrak q_d N)^{O(1)}$ time with the input conventions of [sizes](3_services.md#2_groups/3_services::def::sizes).

**Proof.**

1. **Index and orbit.** Apply [BEJ](../references.md#references::ref::BEJ) to the simple group for the outer bound. The inequality $\mu(T)\le d$ follows from [section](1_presentations.md#2_groups/1_presentations::lem::section) and the point stabilizer of a moved letter. In the natural case $\mu(A_j)=j$ by $|A_j|>(j-1)!$, and [outer](2_sections.md#2_groups/2_sections::lem::outer) gives the faithful action.

   In the other cases let $U<T$ attain the minimum index. It is maximal and nonnormal, so $N_T(U)=U$. Its orbit under the inner group has size $\mu(T)$. The full orbit consists of at most $|\operatorname{Out}(T)|$ such orbits. The inner action is faithful by simplicity. Its intersection with the kernel of the full action is trivial, so the two normal subgroups commute. An automorphism commuting with every inner automorphism fixes every element since $Z(T)=1$. Thus the kernel is trivial.

2. **One construction per type.** For the natural model use [basic](3_services.md#2_groups/3_services::lem::basic). In the listed case enumerate all ordered quadruples of elements of $T$ and form the subgroups they generate, allowing identities as padding. By [BLS](../references.md#references::ref::BLS) a proper subgroup of maximum order occurs. A generator search in the multiplication table computes each order. For the automorphisms test images of a generating pair as in [basic](3_services.md#2_groups/3_services::lem::basic). Applying the resulting list to the characteristic function of $U$ gives the orbit. Apply a specified automorphism to each orbit member to read off its permutation.

   These calculations are polynomial in the table size and the identification data. By [letters](3_services.md#2_groups/3_services::lem::letters) this fits the claimed time. Transporting a map between identified copies gives a specific automorphism of the common model, so the same orbit works for all such maps. $\blacksquare$

---

<a id="2_groups/5_compact::lem::translated"></a>`lem::translated` << [def::compact](#2_groups/5_compact::def::compact)

**Lemma (Translations and permutations of factors).**
Suppose $h$ identified copies of $T$ are permuted with local maps $x\mapsto x^\alpha b$, where $\alpha\in\operatorname{Aut}(T)$ and $b\in T$. The group of these transformations has an explicit faithful permutation action on $2h|Y(T)|$ points.

**Proof.**

Let $i_b(x)=b^{-1}xb$. Represent one map by the pair $(\alpha,\alpha i_b)$ acting on two copies of $Y(T)$. Applying $(\alpha,b)$ and then $(\gamma,c)$ has local parameters $(\alpha\gamma,b^\gamma c)$, and
$$
    (\alpha i_b)(\gamma i_c)=\alpha\gamma i_{b^\gamma c}.
$$
The two permutations determine $\alpha$ and $i_b$ by [small_action](#2_groups/5_compact::lem::small_action), hence also $b$ by centerlessness. Carry both copies along the given permutation of factors. Multiplication follows each coordinate path by the identity just proved. A trivial action must fix every factor and both of its local copies pointwise. This proves faithfulness, including on every correlated subgroup. $\blacksquare$
