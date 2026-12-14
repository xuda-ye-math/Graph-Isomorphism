---
namespace: 5_auxiliary/7_descent
imports:
  - ../1_groups/1_presentations.md
  - ../1_groups/2_sections.md
  - ../2_algebra/1_fields.md
  - 1_forest.md
  - 2_tables.md
  - 4_characters.md
  - 5_encoding.md
  - 6_projections.md
---

# Strict descent and fixed rectangular components

A spanning history must make progress even when both independent projections initially fill the entire space. Two nested choices of the split suffice. For applications inside a quotient algebra, we also need projective lifts over the original field. We prove the required scalar reduction without extending that field or enlarging the component.

## Choosing the two sides

<a id="5_auxiliary/7_descent::thm::descent"></a>`thm::descent` << [5_auxiliary/1_forest::def::normal](1_forest.md#5_auxiliary/1_forest::def::normal), [5_auxiliary/2_tables::def::pair](2_tables.md#5_auxiliary/2_tables::def::pair), [5_auxiliary/6_projections::def::history](6_projections.md#5_auxiliary/6_projections::def::history)

**Theorem (Strict common-algebra descent).**

For a group normalized with $\delta=1/12$ on $s$ letters and a vector problem of dimension $m\ge1$, one can return a restriction or a spanning history with
$$
                           \dim_F M\le\dim_F M_0<m .
$$
Each side uses between $s/3$ and $2s/3$ letters. Including all strict history updates, at most one restriction request occurs, on a non-full side problem of unchanged dimension. The work outside this request and the discovery of history conditions is polynomial in the input and the supplied conditions.

**Proof.**

1. **An active factor.** The factors are perfect by [series](1_forest.md#5_auxiliary/1_forest::def::series). For distinct factors the scalar commutator of two lifts is multiplicative in either variable, independent of choices of scalar. Perfection makes it trivial. Express generators supported on individual factors by [words](2_tables.md#5_auxiliary/2_tables::lem::words). If all lifts are scalar, the answer is independent of the label and [specified](2_tables.md#5_auxiliary/2_tables::lem::specified) suffices. Handle zero vectors directly. Otherwise choose a factor $G_*$ with a nonscalar lift, so $s\ge12$.

2. **Nested splits.** Include fixed letters as trivial singleton factors. Outside $G_*$ accumulate factors until first reaching at least $s/3$ letters. Their product $X'$ uses at most $5s/12$ letters. Set $X=X'\times G_*$ and let $Y$ be the remaining product. Both $X\mid Y$ and $X'\mid(G_*\times Y)$ have the required sizes.

   The inequalities are $s/3\le |{\rm letters}(X')|\le 5s/12$ and $|{\rm letters}(X)|\le s/2$. In particular, the smaller side and the complement of the larger side both have enough letters. These are two candidates for the same split. We test their subspaces by linear algebra and use only one candidate for the recursion.

   Write $R(S)=\langle A,\rho(S)\rangle_F$ and $L(S)=\langle B,\rho(S)\rangle_F$. If $xR(X)\cap xL(Y)\ne V$, take the first split. Otherwise both cyclic spaces equal $V$. Evaluation $R(X)\to V$ at $x$ is injective. Indeed $xz=0$ gives $xL(Y)z=0$ by commutation, hence $z=0$ as an endomorphism.

   Suppose also that $xR(X')=V$. Since evaluation is injective on $R(X)$ and $R(X')\le R(X)$, the two algebras have equal dimension and are equal. Every lift on $G_*$ commutes with $A$ and with every lift on $X'$. Hence it centralizes $R(X')=R(X)$, which contains the lifts on $G_*$ itself. The projective image of the perfect group $G_*$ would be abelian, hence trivial. This contradicts the chosen nonscalar lift.

   Thus $xR(X')$ is proper in this case, so its intersection with $xL(G_*\times Y)$ is proper as well. Choose the strict split and apply [projection](6_projections.md#5_auxiliary/6_projections::thm::projection). Since later histories are subalgebras of the initial intersection, they keep this strict dimension bound. $\blacksquare$

---

## Reducing central defects to signs

<a id="5_auxiliary/7_descent::lem::signs"></a>`lem::signs` << [5_auxiliary/1_forest::def::series](1_forest.md#5_auxiliary/1_forest::def::series)

**Lemma (A unique section modulo signs).**

Let $G$ have a large alternating series and let $1\to Z\to\widehat G\to G\to1$ be a central extension by the multiplicative group of a finite field. Put $\mu=\{1,-1\}\le Z$. The extension $\widehat G/\mu$ of $G$ by $Z/\mu$ has a unique section. Given $G$ as a permutation group and generator lifts as matrices, one can adjust the lifts by central scalars so all word discrepancies lie in $\mu$, in polynomial time.

**Proof.**

1. **A simple factor.** Two sections in a central extension of a perfect group agree because their pointwise quotient is a homomorphism into the center of the extension lying in the abelian kernel. For a natural alternating factor the normalized lifts of [alternating](4_characters.md#5_auxiliary/4_characters::lem::alternating) satisfy its presentation modulo signs. This proves the claim for one factor.

   Induct on $|G|$, starting with the trivial group. We keep the full kernel $Z$ during induction, since dividing by signs first can introduce new elements of order two in the quotient kernel. A minimal nontrivial normal subgroup $N$ of $G$ is a direct product of isomorphic alternating factors $T_1,\ldots,T_b$ permuted transitively.

   The aim of the induction is to remove the defect over $N$ while preserving the kernel used in the induction hypothesis. We first realize the defect on $N$ by a second extension of **all of** $G$, whose kernel consists only of signs. Subtracting that defect by a quotient of a product will leave an extension that splits over $N$ before any signs are removed.

   Indeed the $G$-conjugates of a minimal normal subgroup of $N$ are pairwise commuting when distinct and generate $N$. Each is perfect by [series](1_forest.md#5_auxiliary/1_forest::def::series) and centerless, so their product is direct. A proper nontrivial normal subgroup of one direct factor would be normal in $N$, contradicting minimality there. The series identifies their simple type.

2. **A cover of the induced automorphisms.** Write $T=T_1$. In its preimage let $U$ be the inverse image of the section modulo signs. Then $U$ covers $T$ with kernel $\mu$, and $UZ$ is the full preimage. Uniqueness makes $U$ invariant under lifts of the $T$-normalizer. The induced automorphism group $L$ contains the inner automorphisms $T$ and by [outer](../1_groups/2_sections.md#1_groups/2_sections::lem::outer) is $T$ or the natural symmetric group.

   In the first case use $\widetilde L=U$. In the second, take a lift of a normalizer element acting on $T$ by a transposition. Its conjugation on $U$ fixes $\mu$ and squares to the identity. Indeed an automorphism inducing the identity on $T$ and $\mu$ differs from the identity by a homomorphism $T\to\mu$. Form $\widetilde L=U\rtimes C_2$ using this conjugation and map the involution to the transposition. This is a central cover of $L$ by $\mu$.

   More explicitly, if $\alpha$ fixes $T$ in the quotient and fixes $\mu$ pointwise, then $\alpha(u)u^{-1}\in\mu$ depends only on the image of $u$ in $T$. Centrality makes the resulting map a character, and perfection makes it trivial. Apply this to the square of the lifted transposition action. Thus the semidirect product has the required action of an involution even if the chosen lift in $\widehat G$ itself has larger order.

3. **Matching the whole minimal normal subgroup.** Identify $T$ with $T_i$ by conjugation by $g_i\in G$, with $g_1=1$. For $g\in G$ the coordinate map from $i$ to $i^g$ comes from $g_i g g_{i^g}^{-1}$. These maps with the label motion give a homomorphism into $L^b\rtimes S_b$ by cancellation. On $N$ they are the independent inner automorphisms.

   In $\widetilde L^b\rtimes S_b$ divide the kernel $\mu^b$ by its tuples of product one. This subgroup is normal and the remaining kernel is central, identified with $\mu$ by multiplication. Pull back along the displayed homomorphism to obtain an extension $G_1$ of $G$ by $\mu$.

   Over $N$ the new preimage consists of $b$ copies of $U$ with their kernels combined by multiplication. Map each to the corresponding conjugate in $\widehat G$ by a lift of $g_i$. Distinct images commute because commutators are central and multiplicative on the perfect projected factors. The product map kills the tuples of product one. This gives a comparison homomorphism $\psi$ over $N$ carrying $\mu$ to its inclusion in $Z$.

   To see the comparison over $N$ explicitly, a tuple $(u_1,\ldots,u_b)$ of lifts determines the projected element of $N$. Map it to $\prod_i \widehat g_i^{-1}u_i\widehat g_i$, where $\widehat g_i$ is the chosen lift of $g_i$. The factors commute as just shown. Two representatives of the same tuple class differ by signs with product one. They have the same image. A tuple of signs with product $z$ maps to $z$, giving exactly the claimed inclusion of kernels.

4. **Cancelling and passing to the quotient.** In $\widehat G\times G_1$ take the pairs with equal image in $G$ and divide by the diagonal copy of $\mu$. Call this group $G_2$. Its central kernel is $Z$ by $(z,w)\mapsto zw^{-1}$. The classes of $(\psi(a),a)$ for $a$ above $N$ give a section there, independent of the lift. Its image $N_2$ is normal in $G_2$ by uniqueness.

   In fact changing $a$ by a sign changes $(\psi(a),a)$ by the diagonal sign killed in the quotient. The graph construction respects products, so it is a section over $N$. Conjugating this section by any element of $G_2$ gives another section over the normal subgroup $N$ after reindexing by the induced conjugation on $N$. They agree because $N$ is perfect. In particular $N_2\cap Z=1$.

   Hence $G_2/N_2$ is a central extension of $G/N$ with the original kernel $Z$. By induction it has a complement to $Z/\mu$ after factoring out $\mu$. In the map

   $$
               G_2/\mu\longrightarrow (G_2/N_2)/\mu
   $$

   take the inverse image of this complement. It contains the image of $N_2$ and reaches every coset of $N$ in $G$, hence projects onto $G$. Its intersection with $Z/\mu$ is trivial since the map in the display is injective on $Z/\mu$. It is the desired complement in $G_2/\mu$.

   Projection of a pair to the first coordinate modulo signs is well defined on $G_2/\mu$. It is surjective onto $\widehat G/\mu$, induces the identity on $G$ and is bijective on the central kernels. Therefore it is an isomorphism. This finishes the induction.

5. **Constructing the lifts.** Begin with commutators of permutation generators and close the generated subgroup under conjugation by generators and inverses. Adjoin a conjugate only when outside the current subgroup. Membership by [sift](../1_groups/1_presentations.md#1_groups/1_presentations::lem::sift) bounds strict enlargements by $\log(s!)$. At closure the quotient is abelian, so the subgroup is $G$ by perfection.

   Evaluate the commutators and conjugates on the given lifts. Modulo $\mu$ they lie in the unique complement since the split central extension is a direct product. Express the original generators in these new ones by [words](2_tables.md#5_auxiliary/2_tables::lem::words) and evaluate those circuits upstairs. The resulting lifts have the required defects. This polynomial procedure needs neither a series as input nor a construction of $G_1,G_2$. $\blacksquare$

---

## Two normalizing systems

<a id="5_auxiliary/7_descent::def::systems"></a>`def::systems` << [2_algebra/1_fields::def::field_data](../2_algebra/1_fields.md#2_algebra/1_fields::def::field_data), [1_groups/1_presentations::def::presentation](../1_groups/1_presentations.md#1_groups/1_presentations::def::presentation)

**Definition (A comparison in an algebra).**

Let $W$ be an explicit unital $F$-algebra, and $A,B\le W$ unital products of full matrix algebras over finite extensions of $F$, with their coordinates given. Two systems $p_h,r_h\in W^\times$ for $h\in H\le S_s$ normalize $A,B$ respectively. They have identity lifts at the identity and satisfy
$$
                 p_g p_h\in A^\times p_{gh},\qquad
                 r_g r_h\in B^\times r_{gh}.
$$
The data are required only on generators. Changes of lift are absorbed by left corrections. Compare $x,y\in W$ by seeking
$$
                      r_h^{-1} b\,x\,a p_h=y,\qquad
                           a\in A^\times,\quad b\in B^\times .
$$
A rectangle is $fWe$ for a primitive central idempotent $e$ of $A$ and one $f$ of $B$. The induced motions are $e\mapsto p_h^{-1}e p_h$ and $f\mapsto r_h^{-1} f r_h$.

---

<a id="5_auxiliary/7_descent::lem::inner"></a>`lem::inner` << [2_algebra/1_fields::def::field_data](../2_algebra/1_fields.md#2_algebra/1_fields::def::field_data)

**Lemma (Implementing a matrix algebra automorphism).**

An automorphism of a full matrix algebra over $K$ fixing $K$ pointwise is conjugation by an explicit invertible matrix, unique up to scalar. Its construction takes polynomial time in the field and matrix data.

**Proof.**

The images of the diagonal matrix units are nonzero orthogonal idempotents summing to the identity. Each therefore has rank one. Choose a nonzero row in the first image and multiply by the images of $E_{1j}$ to obtain a basis, since multiplication back by the images of $E_{j1}$ recovers the row. In that basis the images act as the original matrix units. Any two implementing matrices differ by a matrix centralizing all units $E_{ij}$, hence by a scalar. $\blacksquare$

---

<a id="5_auxiliary/7_descent::thm::rectangle"></a>`thm::rectangle` << [def::systems](#5_auxiliary/7_descent::def::systems), [5_auxiliary/1_forest::def::series](1_forest.md#5_auxiliary/1_forest::def::series)

**Theorem (A fixed rectangle over the original field).**

When $H$ has a large alternating series and fixes $e,f$, its comparison on $V=fWe\ne0$ is a vector problem with two commuting corrections, of dimension exactly $\dim_F V$. The conversion takes polynomial time. In an orbit of $t$ pairs of idempotents under a larger group each rectangle has dimension at most $(\dim_F W)/t$. A prescribed movement of a pair reduces to a fixed-pair problem on a translated stabilizer, where the series hypothesis is needed only for the conversion.

**Proof.**

1. **Centralizing the coefficients.** Since $e$ is fixed, $e p_h=p_h e$ is a unit in $eWe$ normalizing $eA$. The center of this matrix algebra is a finite field. Its automorphisms over $F$ are cyclic by the field argument of [encode](5_encoding.md#5_auxiliary/5_encoding::thm::encode). The induced group action on the center is genuine, so perfection makes it trivial. Correct each generator on the left in $(eA)^\times$ by [inner](#5_auxiliary/7_descent::lem::inner) to centralize $eA$.

   Words in the adjusted lifts at the same permutation differ by a left unit of $eA$ centralizing $eA$, hence by a central field unit. Adjoining all those field units over the identity gives a central extension of $H$. Apply [signs](#5_auxiliary/7_descent::lem::signs) to obtain $P_h$ in the allowed cosets commuting with $eA$ and multiplying up to signs. Apply the same construction to $f r_h$ and $fB$ to obtain $R_h$. The algorithm uses only generator circuits.

2. **An $F$-projective action.** Set
   $$
                              v\rho(h)=R_h^{-1}vP_h.
   $$
   Both defects are signs, so the total defect is an $F$-scalar even if the two centers are different fields. The actions of $eA$ on the right and $fB$ on the left commute and centralize these lifts. They are faithful since the kernels are ideals in simple algebras and the identities act nontrivially. Left multiplication uses the opposite algebra. Changing the two generator lifts merely changes the allowed corrections. This gives exactly the required equation, with no change of dimension.

   In more detail, if $P_gP_h=\epsilon P_{gh}$ and $R_gR_h=\epsilon'R_{gh}$, two successive applications give

   $$
           (R_g^{-1}vP_g)\rho(h)
              =(R_gR_h)^{-1}v(P_gP_h)
              =(\epsilon/\epsilon') R_{gh}^{-1}vP_{gh}.
   $$

   Both signs lie in the original prime field and act in the same way from either side. Arbitrary scalars in the two center fields would not justify the last equality over $F$. This is the reason for the sign reduction.

3. **Orbit accounting.** The rectangles sum directly to $W$ by the two decompositions of the identity and orthogonality on each side. Their maps $v\mapsto r_h^{-1}v p_h$ are invertible to the indicated targets. Thus all $t$ dimensions in one orbit are equal.

   For a movement $h_0$ to the desired target every other such movement has the form $g h_0$ with $g$ fixing the source pair. Choose product lifts and replace the target by $r_{h_0} y p_{h_0}^{-1}$. Discrepancies are left units absorbed in the source blocks. A zero rectangle is settled by direct comparison. $\blacksquare$
