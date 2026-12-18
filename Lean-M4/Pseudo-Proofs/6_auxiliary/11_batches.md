---
namespace: 6_auxiliary/11_batches
imports:
  - ../2_groups/1_presentations.md
  - ../3_algebra/1_fields.md
  - 2_tables.md
  - 5_encoding.md
  - 6_projections.md
  - 7_descent.md
  - 8_prescriptions.md
---

# Batches of constraints on a center map

A comparison can require one change of basis to satisfy many constraints on a single matrix space. We first separate small indexed batches. When a batch succeeds with all labels, its projected algebra and a few witnesses describe the maps needed at the next stage.

## Conditions and witnesses

<a id="6_auxiliary/11_batches::def::cosets"></a>`def::cosets` << [2_groups/1_presentations::def::presentation](../2_groups/1_presentations.md#2_groups/1_presentations::def::presentation), [3_algebra/1_fields::def::field_data](../3_algebra/1_fields.md#3_algebra/1_fields::def::field_data)

**Definition (Cosets at leaves).**

Let $H\le S_s$, $s\ge1$, act transitively on a set of $u$ centers and on a set of leaves projecting equivariantly to them, $w$ leaves per center. At a center $i$ take $P(i)=K_i^p$ where $[K_i:F]=\ell$.

The prescribed $F$-isomorphisms $\gamma_{i,h}:K_i\to K_{i^h}$ compose exactly. For each leaf $z$ above $i$ give a proper unital $F$-subalgebra $C_z<\operatorname{End}_{K_i}P(i)$. The prescribed source and target sets of invertible $\gamma_{i,h}$-semilinear maps are
$$
             \mathcal S_{z,h}=C_z^\times U_{z,h},\qquad
             \mathcal T_{z,h}=C_z^\times U_{z,h}V_{z^h}.
$$
Here $V_z$ is invertible and $K_i$-linear, $U_{z,1}=1$,
$$
             U_{z,h}^{-1}C_z U_{z,h}=C_{z^h},\qquad
             U_{z,g}U_{z^g,h}\in C_z^\times U_{z,gh}.
$$
The data on generators and all $V_z$ suffice. Seek one map $S_i$ in all the prescribed sets at the leaves above $i$, independently for each $i$. The source problem uses $\mathcal S$ and the target problem uses $\mathcal T$.

We also allow the laws to hold on words in generators and inverses, with free cancellation, $1$ the empty word and genuine field and label motions. Inverse steps use inverse maps at the moved leaves up to the prescribed unit cosets. Require that at any identity-permutation word $d$ the source sets above $i$ contain one common scalar $c_{i,d}\in K_i^\times$. The scalar may depend on the word and the center. Any solution for a word can be transferred to another word for the same permutation by composing with simultaneous scalars and their inverses. This remains true for a subset of the leaves. We keep the actual maps for the chosen words.

A full relaxation supplies a source subgroup and a target right coset above all labels, or above all words in the word version. They contain the respective true solutions including their center maps. The kernel at the identity, or at the empty word, is a product over centers of unit groups of explicit proper unital $F$-subalgebras. Allowed comparisons conjugate the source algebras onto the corresponding source or target ones. Supply generator witnesses and an identity target witness. In the word version retain the specified simultaneous scalars.

---

<a id="6_auxiliary/11_batches::def::arrows"></a>`def::arrows` << [def::cosets](#6_auxiliary/11_batches::def::cosets)

**Definition (Arrow comparison).**

On a transitive family of indices $z$ over centers $i$, an arrow is a $K_i$-linear map
$$
               N_z:P(i)\longrightarrow Q_z\otimes_{E_z}D_z
$$
where $E_z/K_i$ is a finite extension. Both tensor factors are nonzero, and their respective dimensions over $E_z$ are constant on the index orbit. Use a target arrow $N'_z$ of the same type. The leaf field motions extend $\gamma_{i,h}$ and compose exactly. Prescribed invertible semilinear maps $d_{z,h}$ on $D_z$ have those motions and compose up to scalar. A comparison at $h$ requires
$$
                    N_z(T_z\otimes d_{z,h})=S_i N'_{z^h}
$$
for independent invertible semilinear $T_z$ on the $Q_z$ with the same field motions. Use $N$ instead of $N'$ for source comparisons. A batch uses one center map for its whole list and independent leaf variables. Its projected source algebra consists of center coordinates of solutions to the source equations at the identity allowing singular variables, with $d_{z,1}=1$.

---

<a id="6_auxiliary/11_batches::lem::cover"></a>`lem::cover` << [2_groups/1_presentations::def::presentation](../2_groups/1_presentations.md#2_groups/1_presentations::def::presentation)

**Lemma (A transitive indexed cover).**

Suppose $G\le S_s$, $s\ge1$, acts transitively on $n$ explicit objects. For $1\le R\le n$ one can cover them by subsets indexed by a transitive $G$-set of size $k$ with
$$
              R\le k\le s^2 R,\qquad
               \text{size of each subset}\ \le 2^s n/k .
$$
The stabilizer of each index is transitive on its subset. Indices may have identical subsets. The construction takes $2^{O(s)}N^{O(1)}$ time and extends equivariantly to a transitive family of parent indices.

**Proof.**

1. **First crossing.** Let $K=G_z$ for one object $z$. For prefixes $A$ in any order of the letters use setwise stabilizers and put
   $$
                  J_A=\{g\in G_A:g|_A\in K_A|_A\}.
   $$
   The indices $[G:J_A]$ begin at one and end at $n$. When a letter is appended, fix it first in $J_A$ and then restrict the old action on $A$ to the image of the same point stabilizer in $K_A$. Each costs index at most $s$. The resulting subgroup lies in the new prefix subgroup. At the first crossing of $R$, take $J=J_A$ and $k=[G:J]$.

   Concretely let $a$ be the new letter and write $J'=J_A\cap G_a$. In $J'$ require the restriction to $A$ to lie in the restriction of $K_A\cap G_a$. The index of this second cut is at most $[K_A:K_A\cap G_a]\le s$. A witness in $K_A\cap G_a$ agrees on every old letter and fixes $a$, so it witnesses membership in $J_{A\cup\{a\}}$. Thus each new index is at most $s^2$ times the preceding one. The indices need not be monotone for the first crossing argument.

2. **Cover and computation.** Index by $Jg$ the subset $(z^J)^g$. Its size is
   $$
              [J:J\cap K]=n[K:K_A]/k\le2^s n/k
   $$
   since $J\cap K=K_A$. Indeed membership in both $J$ and $K$ implies setwise preservation of $A$ inside $K$, and every element of $K_A$ witnesses its own restriction. Also $[K:K_A]$ counts translates of a subset of the $s$ letters. The equality follows by writing $[G:K_A]$ once through $K$ and once through $J$.

   The subsets cover because every object is some $z^g$ and hence lies in $(z^J)^g$. The stabilizer of $Jg$ is $g^{-1}Jg$, transitive on that subset even when another index specifies the same subset. For parents $Gg$ in an overgroup use the cosets of $J$ in that overgroup with the natural projection. Setwise stabilizers use orbits of at most $2^s$ subsets. Test $J_A$ membership by permutation membership in the restriction image. Search the cosets by generators through the first crossing, using [words](2_tables.md#6_auxiliary/2_tables::lem::words) for generator lists and expressions. $\blacksquare$

---

## From linear cosets to arrows

<a id="6_auxiliary/11_batches::lem::convert"></a>`lem::convert` << [def::cosets](#6_auxiliary/11_batches::def::cosets), [def::arrows](#6_auxiliary/11_batches::def::arrows)

**Lemma (One transitive set of necessary arrows).**

Suppose every $C_z$ is a proper $K_i$-algebra and the cosets are defined on permutations. Regard the leaves as children of parent indices over the original centers, with equivariant maps between levels. One can replace the child conditions by arrows, retaining every actual center map in both problems. The new indices form one transitive set. The sum of their output dimensions over any one child is at most $p$ over its center field, and each selected arrow has proper projected source algebra.

**Proof.**

1. **Nonzero radical.** The alternatives are uniform by conjugation and transitivity. If $\operatorname{rad} C_z\ne0$, let $L_z=P(i)\operatorname{rad} C_z$. It is nonzero by faithfulness and proper by nilpotence. Take the quotient arrow $\pi_z$ by $L_z$ and target arrow $V_z^{-1}\pi_z$.

   Use a one-dimensional prescribed factor over the center field with its entrywise field motion. The witnesses carry the kernels to the required source or target kernels by conjugation and induce invertible maps on the quotients. Even a singular homogeneous center endomorphism must preserve $L_z$, a proper condition.

   In the target test write $S_i=c U_{z,h}V_{z^h}$ with $c\in C_z^\times$. Then

   $$
         S_i (V_{z^h}^{-1}\pi_{z^h})=c U_{z,h}\pi_{z^h}.
   $$

   The right side kills $L_z$ and induces an isomorphism of the quotients. Thus the target arrow at a leaf uses its own $V^{-1}$, evaluated at the moved leaf when used in the comparison. This same cancellation works for the summand projections below.

2. **Semisimple decomposition.** If the radical vanishes, compute by [field_cost](../3_algebra/1_fields.md#3_algebra/1_fields::thm::field_cost)
   $$
   \begin{aligned}
        P(i)&=\bigoplus_a Q_{z,a}\otimes_{E_{z,a}}D_{z,a},\\
        C_z&=\prod_a
              \bigl(\operatorname{End}_{E_{z,a}}Q_{z,a}\otimes1_{D_{z,a}}\bigr).
   \end{aligned}
   $$
   Split by the central idempotents and then identify the diagonal images using the matrix units. A basis of the first diagonal image over its center field supplies a basis of the multiplicity space $D_{z,a}$. Faithfulness makes every summand nonzero.

   Conjugation by $U_{z,h}$ transports summands and their center fields compatibly with the original field motions. Remove the field change and implement the matrix algebra isomorphism on $Q$ by [inner](7_descent.md#6_auxiliary/7_descent::lem::inner). What remains commutes with the matrix units, hence acts identically on each copy of the multiplicity space.

   This gives a tensor of semilinear maps on $Q,D$. The second map is unique up to scalar by uniqueness of the first implementer up to scalar. Changing the witness by a left unit changes only the free first factor. Thus summand and field motions compose genuinely and the prescribed second maps compose projectively.

   In coordinates, an endomorphism commuting with every diagonal matrix unit preserves each diagonal copy. Commuting also with $E_{ab}$ identifies its restrictions on the $a$-th and $b$-th copies. After the field and matrix change this leaves exactly one free map on the multiplicity space. Replacing the change on $Q$ by a scalar multiple replaces the change on $D$ by the reciprocal multiple, leaving their tensor unchanged.

3. **Choosing an orbit.** Use one $H$-orbit of pairs $(z,a)$. It projects onto all children. Use the summand projections $\pi_{z,a}$ and target arrows $V_z^{-1}\pi_{z,a}$. Every allowed map satisfies the arrow equations, including target maps by cancellation of $V_{z^h}$.

   With several summands the projection kernel is proper nonzero and must be preserved in the homogeneous problem. With one summand the projected algebra is precisely $C_z$. This proves properness. The dimension bound follows from the direct sum. All computations use explicit bases on the original spaces. $\blacksquare$

---

<a id="6_auxiliary/11_batches::lem::batch"></a>`lem::batch` << [def::arrows](#6_auxiliary/11_batches::def::arrows)

**Lemma (Comparing two indexed batches).**

Let $b$ parent indices be transitive under $H$, each with an arrow batch of total output dimension at most $L$ over its center field. Assume the total set of arrow indices is transitive. Suppose the projected source algebra is proper at some parent. With fresh center maps for distinct parents one obtains either full comparison cosets with proper projected algebras at every parent or a non-full compatible table on the $b$ indices.

Only in the table case are exact requests needed. There are at most $2^s b^2$ on subgroups of $H$, with genuine actions and dimension at most $2^{O(s)}(p+L)^2$ over a center field. The work outside the requests is $2^{O(s)}N^{O(1)}$.

**Proof.**

1. **Comparison laws.** Leaf witnesses compose and invert since scalar discrepancies in $d$ are absorbed by the free $T$. The homogeneous tuple equations at the identity form a unital algebra. Its center projection is the intersection of the individual projections, because the leaf variables are independent.

   Its units are exactly the invertible tuples by inverse closure. By [lift](2_tables.md#6_auxiliary/2_tables::lem::lift) their projected units fill the unit group of the projected algebra. Each witness conjugates this algebra onto the corresponding destination algebra. Indeed conjugate the center and leaf coordinates by $S_i,T_z$ respectively and substitute into the equations. Inverse transport proves equality.

   First test the identity to the target at every parent. If all these tests pass, test every generator on the source. This is equivalent to full target projection by composition and inversion. On success the projected algebras are all proper by transitivity. Each allowed source map at a parent is a projected unit times a fixed pass, by composing with the inverse pass. Target maps have the additional final identity witness. This supplies the claimed cosets.

   These tests are carried out on individual parent movements, with no agreement imposed between center maps of different parents. On success keep the projected algebra, one projected map per generator movement, and one projected identity target map per parent. The kernel at a parent is obtained by projecting the **linear** solution space for the homogeneous equations. The unit lifting argument then justifies using the units of that projection. No enumeration of the possible center maps is required.

2. **The first failure.** On failure form a table of the exact comparisons between parent indices, including the required index movement even for repeated subsets. A comparison, the inverse of a second with the same target, and a third with the new source compose to give the required ternary rule. The failing test precludes a full projected answer. Use [tables](2_tables.md#6_auxiliary/2_tables::lem::tables).

3. **A branch over one field.** For a prescribed parent movement split its transporter according to the source stabilizer's action on $K_i$. There are at most $2^s$ branches by [abelian](6_projections.md#6_auxiliary/6_projections::lem::abelian). Write a branch as $G\tau$ with $G$ fixing the parent and its field pointwise. Choose a semilinear center identification $S^0$ for $\tau$ and free semilinear identifications $T_z^0$ on the leaf factors. Pull each destination arrow back to the original batch as
   $$
                 S^0 N'_{z^\tau}(T_z^0\otimes d_{z,\tau})^{-1}.
   $$
   These are $K_i$-linear arrows. The remaining maps at $g\in G$ are linear at the center and have leaf field motions fixing $K_i$. Composing with the identifications recovers exactly the old comparison, since the free factors absorb scalar changes.

4. **Encoding the branch.** Apply [encode](5_encoding.md#6_auxiliary/5_encoding::thm::encode) over $K_i$ to the direct sum of the leaf outputs. Its enlargement $U$ has dimension at most $2^{O(s)}L$. The operator domain has dimension $2^{O(s)}$, since even the whole transitive set of arrow indices has size at most $s!$, absorbing the extra logarithm.

   On $P(i)\oplus U$ include the identity, projection onto $P(i)$, the leaf prescriptions extended by zero, and one fixed operator from $P(i)$ to the designated sum of outputs with components the source or pulled-back target arrows. The projections force the block splitting. The last equation is the simultaneous batch comparison by uniqueness of the leaf extension.

   Vectorize on the space of linear maps from the operator domain to $\operatorname{End}_{K_i}(P(i)\oplus U)$ as in [operators](8_prescriptions.md#6_auxiliary/8_prescriptions::cor::operators). The contragredient action on the argument is genuine. Two commuting output corrections are forced to be inverse by the identity coordinate. The dimension is at most $2^{O(s)}(p+L)^2$.

   Namely, if the two output corrections act by $Z\mapsto B Z A$, the coordinate containing the identity says $BA=1$. The projection coordinate then says the change of basis commutes with the projection and is block diagonal. On the enlargement the remaining leaf operators determine the extension. On the block from $P(i)$ to the outputs the equation is precisely the arrow equation, one component per leaf.

   Use [specified](2_tables.md#6_auxiliary/2_tables::lem::specified) for specified movements, recovering actual center witnesses. For exact answers translate the branch cosets back, taking the union. When nonempty it is a coset by the comparison law. Take a passing representative and generate with the source subgroups and all other representatives times its inverse. This proves the bounds. $\blacksquare$
