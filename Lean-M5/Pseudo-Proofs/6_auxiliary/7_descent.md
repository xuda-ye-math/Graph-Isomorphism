---
namespace: 6_auxiliary/7_descent
imports:
  - ../2_groups/1_presentations.md
  - ../3_algebra/1_fields.md
  - 1_forest.md
  - 2_tables.md
  - 4_characters.md
  - 5_encoding.md
  - 6_projections.md
---

# Strict descent and fixed rectangular components

A spanning history must make progress even when both independent projections initially fill the entire space. Two nested choices of the split suffice. For applications inside a quotient algebra, we also need projective lifts over the original field. We prove the required scalar reduction without extending that field or enlarging the component.

## Choosing the two sides

<a id="6_auxiliary/7_descent::thm::descent"></a>`thm::descent` << [6_auxiliary/1_forest::def::normal](1_forest.md#6_auxiliary/1_forest::def::normal), [6_auxiliary/2_tables::def::pair](2_tables.md#6_auxiliary/2_tables::def::pair), [6_auxiliary/6_projections::def::history](6_projections.md#6_auxiliary/6_projections::def::history)

**Theorem (Strict common-algebra descent).**

For a group normalized with $\delta=1/12$ on $s$ letters and a vector problem of dimension $m\ge1$, one can return a restriction or a spanning history with
$$
                           \dim_F M\le\dim_F M_0<m .
$$
Each side uses between $s/3$ and $2s/3$ letters. Including all strict history updates, at most one restriction request occurs, on a non-full side problem of unchanged dimension. The work outside this request and the discovery of history conditions is polynomial in the input and the supplied conditions.

**Proof.**

1. **An active factor.** The factors are perfect by [series](1_forest.md#6_auxiliary/1_forest::def::series). For distinct factors the scalar commutator of two lifts is multiplicative in either variable, independent of choices of scalar. Perfection makes it trivial. Express generators supported on individual factors by [words](2_tables.md#6_auxiliary/2_tables::lem::words). If all lifts are scalar, the answer is independent of the label and [specified](2_tables.md#6_auxiliary/2_tables::lem::specified) suffices. Handle zero vectors directly. Otherwise choose a factor $G_*$ with a nonscalar lift, so $s\ge12$.

2. **Nested splits.** Include fixed letters as trivial singleton factors. Outside $G_*$ accumulate factors until first reaching at least $s/3$ letters. Their product $X'$ uses at most $5s/12$ letters. Set $X=X'\times G_*$ and let $Y$ be the remaining product. Both $X\mid Y$ and $X'\mid(G_*\times Y)$ have the required sizes.

   The inequalities are $s/3\le |{\rm letters}(X')|\le 5s/12$ and $|{\rm letters}(X)|\le s/2$. In particular, the smaller side and the complement of the larger side both have enough letters. These are two candidates for the same split. We test their subspaces by linear algebra and use only one candidate for the recursion.

   Write $R(S)=\langle A,\rho(S)\rangle_F$ and $L(S)=\langle B,\rho(S)\rangle_F$. If $xR(X)\cap xL(Y)\ne V$, take the first split. Otherwise both cyclic spaces equal $V$. Evaluation $R(X)\to V$ at $x$ is injective. Indeed $xz=0$ gives $xL(Y)z=0$ by commutation, hence $z=0$ as an endomorphism.

   Suppose also that $xR(X')=V$. Since evaluation is injective on $R(X)$ and $R(X')\le R(X)$, the two algebras have equal dimension and are equal. Every lift on $G_*$ commutes with $A$ and with every lift on $X'$. Hence it centralizes $R(X')=R(X)$, which contains the lifts on $G_*$ itself. The projective image of the perfect group $G_*$ would be abelian, hence trivial. This contradicts the chosen nonscalar lift.

   Thus $xR(X')$ is proper in this case, so its intersection with $xL(G_*\times Y)$ is proper as well. Choose the strict split and apply [projection](6_projections.md#6_auxiliary/6_projections::thm::projection). Since later histories are subalgebras of the initial intersection, they keep this strict dimension bound. $\blacksquare$

---

## Reducing central defects to signs

<a id="6_auxiliary/7_descent::lem::signs"></a>`lem::signs` << [6_auxiliary/1_forest::def::series](1_forest.md#6_auxiliary/1_forest::def::series)

**Lemma (A unique section modulo signs).**

Let $G$ have a large alternating series and let $1\to Z\to\widehat G\to G\to1$ be a central extension by the multiplicative group of a finite field. Put $\mu=\{1,-1\}\le Z$. The extension $\widehat G/\mu$ of $G$ by $Z/\mu$ has a unique section. Given $G$ as a permutation group and generator lifts as matrices, one can adjust the lifts by central scalars so all word discrepancies lie in $\mu$, in polynomial time.

**Proof.**

1. **Sections over the simple factors.** Put $E=\widehat G/\mu$. Two sections over the same perfect subgroup agree, since their pointwise quotient is a homomorphism to the abelian central kernel $Z/\mu$. For a natural alternating factor the normalized lifts in [alternating](4_characters.md#6_auxiliary/4_characters::lem::alternating) satisfy the defining relations in $E$. They give the required section, also in characteristic two.

   Induct on $|G|$, starting with the trivial group. If $G\ne1$ write $G=L\rtimes K$ as in [decomposition](4_characters.md#6_auxiliary/4_characters::lem::decomposition). The sections over the simple factors of $L$ commute. Indeed, fixing a lift in one section, its commutator with the other section takes values in the central kernel and is multiplicative there. Perfection makes it trivial. Multiplication therefore gives a section $s_L:L\to E$.

2. **Combining the sections.** The complement $K$ has a large alternating series and smaller order than $G$. Apply induction to the full preimage of $K$ in $\widehat G$, whose kernel is still $Z$. This supplies a section $s_K:K\to E$. For $k\in K$ both sides of
   $$
     s_K(k)^{-1}s_L(l)s_K(k)=s_L(k^{-1}lk)
   $$
   lift the same automorphism of $L$. They agree by uniqueness after precomposing with its inverse. Consequently $lk\mapsto s_L(l)s_K(k)$ is a homomorphism. The decomposition $lk$ is unique, so this defines the required section on $G$.

3. **Constructing the lifts.** Begin with commutators of permutation generators and close the generated subgroup under conjugation by generators and inverses. Adjoin a conjugate only when outside the current subgroup. Membership by [sift](../2_groups/1_presentations.md#2_groups/1_presentations::lem::sift) bounds strict enlargements by $\log(s!)$. At closure the quotient is abelian, so the subgroup is $G$ by perfection.

   Evaluate the commutators and conjugates on the given lifts. Modulo $\mu$ they lie in the unique complement since the split central extension is a direct product. Express the original generators in these new ones by [words](2_tables.md#6_auxiliary/2_tables::lem::words) and evaluate those circuits upstairs. The resulting lifts have the required defects. This polynomial procedure needs no series, decomposition of $L$ or complement $K$ as input. $\blacksquare$

---

## Two normalizing systems

<a id="6_auxiliary/7_descent::def::systems"></a>`def::systems` << [3_algebra/1_fields::def::field_data](../3_algebra/1_fields.md#3_algebra/1_fields::def::field_data), [2_groups/1_presentations::def::presentation](../2_groups/1_presentations.md#2_groups/1_presentations::def::presentation)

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

<a id="6_auxiliary/7_descent::lem::inner"></a>`lem::inner` << [3_algebra/1_fields::def::field_data](../3_algebra/1_fields.md#3_algebra/1_fields::def::field_data)

**Lemma (Implementing a matrix algebra automorphism).**

An automorphism of a full matrix algebra over $K$ fixing $K$ pointwise is conjugation by an explicit invertible matrix, unique up to scalar. Its construction takes polynomial time in the field and matrix data.

**Proof.**

The images of the diagonal matrix units are nonzero orthogonal idempotents summing to the identity. Each therefore has rank one. Choose a nonzero row in the first image and multiply by the images of $E_{1j}$ to obtain a basis, since multiplication back by the images of $E_{j1}$ recovers the row. In that basis the images act as the original matrix units. Any two implementing matrices differ by a matrix centralizing all units $E_{ij}$, hence by a scalar. $\blacksquare$

---

<a id="6_auxiliary/7_descent::thm::rectangle"></a>`thm::rectangle` << [def::systems](#6_auxiliary/7_descent::def::systems), [6_auxiliary/1_forest::def::series](1_forest.md#6_auxiliary/1_forest::def::series)

**Theorem (A fixed rectangle over the original field).**

When $H$ has a large alternating series and fixes $e,f$, its comparison on $V=fWe\ne0$ is a vector problem with two commuting corrections, of dimension exactly $\dim_F V$. The conversion takes polynomial time. In an orbit of $t$ pairs of idempotents under a larger group each rectangle has dimension at most $(\dim_F W)/t$. A prescribed movement of a pair reduces to a fixed-pair problem on a translated stabilizer, where the series hypothesis is needed only for the conversion.

**Proof.**

1. **Centralizing the coefficients.** Since $e$ is fixed, $e p_h=p_h e$ is a unit in $eWe$ normalizing $eA$. The center of this matrix algebra is a finite field. Its automorphisms over $F$ are cyclic by the field argument of [encode](5_encoding.md#6_auxiliary/5_encoding::thm::encode). The induced group action on the center is genuine, so perfection makes it trivial. Correct each generator on the left in $(eA)^\times$ by [inner](#6_auxiliary/7_descent::lem::inner) to centralize $eA$.

   Words in the adjusted lifts at the same permutation differ by a left unit of $eA$ centralizing $eA$, hence by a central field unit. Adjoining all those field units over the identity gives a central extension of $H$. Apply [signs](#6_auxiliary/7_descent::lem::signs) to obtain $P_h$ in the allowed cosets commuting with $eA$ and multiplying up to signs. Apply the same construction to $f r_h$ and $fB$ to obtain $R_h$. The algorithm uses only generator circuits.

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
