---
namespace: 7_vectors/4_sources
imports:
  - ../2_groups/1_presentations.md
  - ../2_groups/2_sections.md
  - ../2_groups/3_services.md
  - ../5_positions/3_batches.md
  - 1_slots.md
  - 3_coordinates.md
---

# Two transitive orbits and the weight of active factors

The number of active tensor factors alone would give too weak a time bound. Here we use the origin of the module as a normal elementary section of a permutation group. Two transitive orbits suffice for the required constituent of the endomorphism algebra.

## Normal sections and two transitive orbits

<a id="7_vectors/4_sources::def::minimum"></a>`def::minimum`

**Definition (Minimal index).**
For a nonabelian finite simple group $T$ let $\mu(T)$ be the least index of a proper subgroup. It equals the least degree of a faithful permutation action. The coset action of any proper subgroup is faithful by simplicity, and any faithful action has a nontrivial orbit.

---

<a id="7_vectors/4_sources::lem::transitive"></a>`lem::transitive` << [def::minimum](#7_vectors/4_sources::def::minimum)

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

   When $u=1$, the quotient by $MZ$ is solvable by solvability of the outer automorphism group, as used in [outer](../2_groups/2_sections.md#2_groups/2_sections::lem::outer). Hence $\psi(MZ)$ is the entire product. Each of $M,Z$ supplies at most one simple factor with minimal index at most $a$.

   When $u>1$ each $\psi_i$ kills $M$ and $Z$. A nontrivial image of either would be simple, whereas the map would be injective there by minimal normality. Conjugation on the $u$ simple factors of $M$ is transitive. Its kernel modulo $MZ$ embeds in $\operatorname{Out}(S)^u$, a solvable group. Thus $\psi$ factors through the transitive action on those factors.

   To see $u<a$, choose a prime $p$ dividing $|S|$. The group $M$ contains an elementary abelian group of rank $u$. On each orbit of this group the image is regular of order $p^{b_j}$, since a faithful abelian transitive action is regular. The simultaneous restriction to the orbits is injective, so $u\le\sum_j b_j$. From $b_j\le p^{b_j}/p$ we get $\sum_j b_j\le a/p<a$. Induction on the transitive action on the factors is therefore valid. $\blacksquare$

---

<a id="7_vectors/4_sources::def::source"></a>`def::source` << [def::minimum](#7_vectors/4_sources::def::minimum)

**Definition (Module from a normal section).**
Let $G\le S_a$ with $a\ge1$ and let $M=A/B$ be an elementary abelian section with $A,B$ normal in $G$. The action on $M$ is by conjugation. We allow restriction to subgroups, passage to images of the acting group, invariant subspaces, quotients, finite sums of copies, scalar extension and restriction of scalars. A resulting module is considered on a subgroup of the source by lifting group elements through the relevant images.

In particular, a module $U$ over a commuting extension field $E$ of $\mathbb F_p$ can be recovered from its underlying prime-field module by extension and quotient. The equivariant surjection $E\otimes_{\mathbb F_p} U\to U$ sends $e\otimes u$ to $eu$. Write $M^*$ for the linear dual with the contragredient action.

---

<a id="7_vectors/4_sources::lem::inherit"></a>`lem::inherit` << [def::source](#7_vectors/4_sources::def::source)

**Lemma (Following a source).**
For a module constructed as in [source](#7_vectors/4_sources::def::source) over a finite field of characteristic $p$, its underlying prime-field module on the last lifted subgroup $K\le G$ is a subquotient of $M^{\oplus u}|_K$ for some $u$. The permutation domain still has $a$ points.

**Proof.**

Start with $K=G$ and $u=1$. For a restriction through an image take the inverse image of the subgroup in $K$. Passing to the image itself only factors out a kernel acting trivially. For a subspace or quotient of $U/W$ take its inverse image in $U$. Taking a sum of copies repeats the ambient sum.

A scalar extension of degree $e$ gives $e$ copies on restriction to the old field by choosing a basis of the extension. Restricting scalars or recognizing an already commuting field leaves the underlying prime-field action unchanged. Induction proves the assertion. The copies belong to the module and never require extra permutation points. $\blacksquare$

---

<a id="7_vectors/4_sources::lem::two"></a>`lem::two` << [def::source](#7_vectors/4_sources::def::source)

**Lemma (Two orbits for the adjoint).**
Let $V$ come from [source](#7_vectors/4_sources::def::source). On any further restriction take a simple constituent of the conjugation action on $\operatorname{End}(V)$, allowing scalar extension. For any quotient of the image on that constituent onto a product of nonabelian simple groups $T_i$ one has
$$
                          \prod_i\mu(T_i)\le a^4 .
$$

**Proof.**

1. **Scalar changes.** Apply [inherit](#7_vectors/4_sources::lem::inherit) on the final lifted subgroup. The endomorphisms linear over any larger commuting field form an invariant prime-field subspace of the full endomorphism space. Duals of subquotients are subquotients of duals and tensoring is exact.

   Thus the required constituents come from copies of $M\otimes M^*$, also after scalar extension. In this last step every embedding of the commuting field occurs as a summand upon extension to an algebraic closure, by separability.

2. **Orbit filtration.** Let $K$ be the final lifted subgroup. The action of $A$ on $M=A/B$ is trivial since $[A,A]\le B$. Thus $K\cap A$ acts trivially on the module and on the constituents in question. The map $ka\mapsto k(K\cap A)$ identifies $KA/A$ with $K/(K\cap A)$. Consequently all actions used here extend to $KA$ with exactly the same image. This is the reason to take orbits of $KA$, which contains $A$.

   List these orbits as $\Delta_j$. Put $A_0=A$ and let $A_j$ be the subgroup of $A$ acting trivially on the first $j$ orbits. The submodules $A_j B/B$ filter $M$. The map from $A_{j-1}$ onto $(A_{j-1}B/B)/(A_j B/B)$ kills $A_j$, and $A_{j-1}/A_j$ embeds in the permutation group on $\Delta_j$. Conjugation on this permutation image uses only the restriction of the conjugating element to $\Delta_j$. Thus the module quotient action factors through that single orbit image.

   Filter the dual in reverse order, then filter the tensor product first by one filtration and then by the other on each quotient. Every simple constituent comes from some pair of orbit images, including the possibility of the same orbit twice. Its acting group is therefore a quotient of a subdirect product of two transitive groups of degrees at most $a$.

   Concretely, if a factor has the form $M_i/M_{i+1}$ for a submodule filtration, the annihilators of $M_{i+1}$ and $M_i$ in the dual have quotient $(M_i/M_{i+1})^*$. Taking the successive tensor quotients therefore produces terms supported on $\Delta_i$ and $\Delta_j$ with one dual action. A joint image is a subgroup of the product of the two orbit groups projecting onto both. Any further simple subquotient uses only its image on that term.

3. **Simultaneous factors.** The two projection kernels of that subdirect product commute and are normal. For each nonabelian simple target one of these kernels must have trivial image, since two copies of a nonabelian simple group cannot centralize one another in that group. Assign the target to a projection through which it factors. The joint map from each transitive image onto its assigned targets is surjective by the original joint surjectivity. Apply [transitive](#7_vectors/4_sources::lem::transitive) to each projection. $\blacksquare$

---

## Selecting independent inner automorphisms

<a id="7_vectors/4_sources::lem::permutation"></a>`lem::permutation` << [def::minimum](#7_vectors/4_sources::def::minimum)

**Lemma (Composition factors on a permutation domain).**
For $R\le S_u$ the sum of $\log\mu(T)$ over its nonabelian composition factors, with multiplicity, is at most $c\max(0,u-1)$ for an absolute constant $c$.

**Proof.**

1. **Primitive case.** Induct from $u\le1$. For a primitive group containing $A_u$, the only possible contribution is at most $\log u$. For other primitive groups use the exponential order bound in [Maroti](../references.md#references::ref::Maroti) and $\mu(T)\le |T|$.

2. **Smaller actions.** In the intransitive case take the action on one orbit and its kernel, acting faithfully on the complement. For an imprimitive transitive action with $v$ blocks of size $w$, use the block action and filter its kernel by imposing trivial action on the blocks successively. Each quotient in the filtration embeds in $S_w$. Apply induction and use $(v-1)+v(w-1)=u-1$. $\blacksquare$

---

<a id="7_vectors/4_sources::def::active"></a>`def::active` << [7_vectors/1_slots::def::chief_algebras](1_slots.md#7_vectors/1_slots::def::chief_algebras), [7_vectors/3_coordinates::def::leaf](3_coordinates.md#7_vectors/3_coordinates::def::leaf)

**Definition (Active layers and selected layers).**
Take a homogeneous leaf $V$ with group $H$, chief series $(N_i)$ and matrix factors $\operatorname{End}(X_i)$. Consider the nonabelian layers $M_i=N_i/N_{i-1}=T_i^{r_i}$ with $\dim X_i>1$. These are the active layers in this section. Write $\psi_i:H\to\operatorname{Aut}(M_i)$ for conjugation. Each active layer has $r_i$ slots.

Visit the active indices in increasing order, starting with $I=\varnothing$. Add $i$ to $I$ when
$$
               N_i\cap\bigcap_{j\in I}\ker\psi_j
                           \ \not\le\ N_{i-1}.
$$
In the final state let $\psi$ be the product of the selected maps, $P=\psi(H)$ and $u=\sum_{i\in I}r_i$.

---

<a id="7_vectors/4_sources::lem::selection"></a>`lem::selection` << [def::active](#7_vectors/4_sources::def::active), [def::minimum](#7_vectors/4_sources::def::minimum)

**Lemma (Accounting for skipped layers).**
The product $D=\prod_{i\in I}\operatorname{Inn}(M_i)$ is a normal subgroup of $P$. The active indices omitted from $I$ satisfy
$$
                      \sum_{i\notin I} r_i\log\mu(T_i)=O(u),
$$
where the sum runs only over active layers.

**Proof.**

1. **Selection.** At selection the subgroup in the test is normal in $H$ and has nontrivial image on the chief layer, hence full image there. It acts trivially on earlier selected layers by the test, and on later layers by $N_i\le N_{j-1}$ for $j>i$. Its image under $\psi$ is exactly the individual inner group. This proves inclusion, and normality follows coordinatewise.

2. **Active factors.** For every active $i$ the kernel of $\psi$ on $N_i$ lies in $N_{i-1}$. For selected $i$ this holds because $M_i$ is centerless. For the other indices the final kernel lies in the intersection used in the failed test. Consequently

   $$
                          \psi(N_i)/\psi(N_{i-1})\simeq M_i.
   $$

   Indeed the inverse image of $\psi(N_{i-1})$ in $N_i$ is $N_{i-1}(N_i\cap\ker\psi)=N_{i-1}$. This argument treats a skipped layer by the kernel at the time of its test. Selecting later layers can only shrink that kernel.

   Refining this normal series of $P$ counts all active factors. On passing to $P/D$ we remove precisely the multiset of factors used by the selected layers. This leaves at least the skipped multiset, even when several layers have the same type.

3. **The remaining kernel.** The kernel on the $u$ selected slots in $P/D$ embeds in a product of outer automorphism groups. It is solvable by [outer](../2_groups/2_sections.md#2_groups/2_sections::lem::outer). Thus the skipped factors occur in a subgroup of $S_u$. Apply [permutation](#7_vectors/4_sources::lem::permutation). $\blacksquare$

---

<a id="7_vectors/4_sources::thm::cost"></a>`thm::cost` << [def::active](#7_vectors/4_sources::def::active), [def::minimum](#7_vectors/4_sources::def::minimum), [def::source](#7_vectors/4_sources::def::source)

**Theorem (Slot cost from a permutation source).**
Suppose the representation on the homogeneous leaf comes from an elementary normal section on $a$ points in the sense of [source](#7_vectors/4_sources::def::source). Then
$$
               \sum_{i\ {\rm active}}r_i\log\mu(T_i)
                                =O(\log(a+2)).
$$
In particular, with $T_v$ the simple group of an original slot $v$,
$$
                  \sum_v\log(2+\log|\operatorname{Aut}(T_v)|)
                                =O(\log(a+2)).
$$

**Proof.**

1. **Simultaneous adjoint action.** Restrict to $H_*=\psi^{-1}(D)$ from [selection](#7_vectors/4_sources::lem::selection) and pull it back to the permutation source. In $\operatorname{End}(V)$ multiply the matrix algebras of all selected slots. By [tensor_factors](1_slots.md#7_vectors/1_slots::lem::tensor_factors) and [simple_slots](1_slots.md#7_vectors/1_slots::prop::simple_slots) this identifies their tensor product with a subalgebra. On that algebra the action of $H_*$ factors through $D$. Each simple coordinate acts faithfully by conjugation on its own matrix algebra and trivially on the others, by [projective_section](1_slots.md#7_vectors/1_slots::lem::projective_section) and the individual slot description.

2. **A single constituent.** Extend scalars to an algebraic closure. On each selected matrix algebra choose a nontrivial simple subquotient for its simple coordinate. One exists because otherwise the acting group would have unitriangular image in a basis adapted to a composition series. Such an image is solvable, contradicting faithfulness.

   The external tensor product of these simple modules is a subquotient of the product algebra considered as a module, by exactness of tensor products over a field. It is simple. Indeed the algebra spanned by each group is the full matrix algebra on its simple module, by the decomposition of a finite dimensional algebra modulo its radical over an algebraically closed field. The independent products span the tensor product of these full matrix algebras. The action is faithful since a normal subgroup of $D$ is a subproduct and each factor acts nontrivially.

   For the subquotient assertion, write each chosen constituent as $U_i/W_i$. Then $\bigotimes_i U_i$ is a submodule of the tensor of the matrix algebras. Its map onto $\bigotimes_i(U_i/W_i)$ has kernel the sum of all tensors with at least one $W_i$ factor. The action factors through $D$ and every element of $D$ occurs. This supplies a single constituent to which the two-orbit estimate applies simultaneously, avoiding a separate factor of $a^4$ for every selected slot.

   The image on this one constituent is therefore $D$. By [two](#7_vectors/4_sources::lem::two),

   $$
                           \sum_{i\in I}r_i\log\mu(T_i)
                                      \le4\log a .
   $$

   The empty selection also satisfies the inequality. Thus $u=O(\log(a+2))$ and [selection](#7_vectors/4_sources::lem::selection) accounts for all other active layers.

3. **Local orders.** Use two-generation<sup>[GK](../references.md#references::ref::GK)</sup> and apply [letters](../2_groups/3_services.md#2_groups/3_services::lem::letters) with degree parameter $\mu(T)$ to the slots outside the alternating family $A_j$ for $j\ge7$. Their log automorphism orders are $O(\log^2(\mu(T)+2))$. In the remaining family $\mu(A_j)=j$ since $|A_j|>(j-1)!$, and the automorphism order is $j!$ by [outer](../2_groups/2_sections.md#2_groups/2_sections::lem::outer). In either case each summand in the second assertion is $O(\log\mu(T))$. $\blacksquare$

---

## The resulting cost parameter

<a id="7_vectors/4_sources::def::weight"></a>`def::weight` << [5_positions/3_batches::def::mixed](../5_positions/3_batches.md#5_positions/3_batches::def::mixed), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes)

**Definition (Weights for listed groups).**
Write $r_d=\lceil\log(d+2)\rceil$ and $\mathfrak{q}_d=2^{r_d^2}$. At position $v$ let $\ell_v$ be the log order of the local group, zero at a letter. Use the integer width $a_v=\max(1,\lceil\ell_v\rceil)$ and its binary length $h(a_v)=1+\lfloor\log a_v\rfloor$. Put
$$
              \omega(S)=\sum_{v\in S}h(a_v),\qquad
              \omega=\omega(\text{all positions}).
$$
Since $h(a_v)=\Theta(\log(2+\ell_v))$, the preceding logarithmic estimates apply. The class of a position means its value of $a_v$. Classes are invariant under the entire mixed group.

---

<a id="7_vectors/4_sources::lem::weights"></a>`lem::weights` << [def::weight](#7_vectors/4_sources::def::weight), [def::source](#7_vectors/4_sources::def::source), [7_vectors/3_coordinates::def::leaf](3_coordinates.md#7_vectors/3_coordinates::def::leaf), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes)

**Lemma (Two ways to bound a coordinate weight).**
For a leaf of dimension $m$ with $\log m\le d^5$, consider any mixed instance produced by [reduce](3_coordinates.md#7_vectors/3_coordinates::prop::reduce).

1. If the leaf has a source on $a$ points, then $\omega=O(\log(a+2)+\log m)$.
2. If $m\le (d+2+\log N)^k$ for fixed $k$, then $\omega=O(d+\log N)$ without any source hypothesis.

**Proof.**

1. **Source.** A listed local group at a small slot $v$ is an image of a subgroup of $\operatorname{Aut}(T_v)$ by [formal](3_coordinates.md#7_vectors/3_coordinates::lem::formal). Its weight is $O(\log(2+\log|\operatorname{Aut}(T_v)|))$. Sum over the original small slots using [cost](#7_vectors/4_sources::thm::cost). At large slots each retained letter contributes exactly one. There are at most $128\log m$ such letters in total by [reduce](3_coordinates.md#7_vectors/3_coordinates::prop::reduce). The source is used on the original leaf, before passing to tensor powers.

2. **Dimension.** The same reduction gives at most $129\log m$ positions of width at most $10^5r_d^2$. Therefore
   $$
     \omega=O\bigl(\log m\,\log(r_d+2)\bigr)
             =O\bigl((r_d+\log(1+\log N))\log(r_d+2)\bigr)
             =O(d+\log N)
   $$
   by [absorb](../2_groups/1_presentations.md#2_groups/1_presentations::lem::absorb). For $m=1$ there are no positions and the weight is zero. $\blacksquare$
