---
namespace: 5_positions/5_frames
imports:
  - ../2_groups/1_presentations.md
  - ../2_groups/2_sections.md
  - ../3_algebra/1_fields.md
  - ../3_algebra/3_models.md
  - 1_support.md
  - 2_lifts.md
---

# Frames, movement and short vector tests

A group element can change every vector outside a hyperplane while its difference from the identity has rank one. To detect a small action we keep both the space of differences and the equations for the fixed space. For fixed names we will also need tests of constant length. A single regular mark identifying a whole matrix could cost the square of its dimension in bits. We will use vectors for this extra test instead.

<a id="5_positions/5_frames::def::linear_positions"></a>`def::linear_positions` << [5_positions/1_support::def::slots](1_support.md#5_positions/1_support::def::slots), [3_algebra/1_fields::def::field_data](../3_algebra/1_fields.md#3_algebra/1_fields::def::field_data)

**Definition (Fixed linear positions).**
Let $\mathcal I$ have $k$ elements. At $i\in\mathcal I$ take an explicit finite field $E_i$ of order $q_i$, the row space $V_i=E_i^{n_i}$ with $n_i\ge1$, and a listed group $G_i\le\operatorname{GL}(V_i)$. Use right actions. Supply a subgroup $S$ of $\prod_iG_i$ by generators on the regular domains, with all local matrix evaluations. In a structural assertion one needs only the abstract actions.

Put
$$
 w_i=n_i\lceil\log q_i\rceil,\qquad
 W(I)=\sum_{i\in I}w_i,\qquad W=W(\mathcal I),\qquad
 \mathfrak r\ge\max\bigl(\{3,\lceil\log(k+2)\rceil\}\cup\{w_i:i\in\mathcal I\}\bigr).
$$
Use the same integer $\mathfrak r$ on restrictions to fewer positions. The number $w_i$ bounds the bits in a vector when one field element is encoded by its index. The constructions can also use polynomial basis coordinates, with polynomial conversion cost. The log order of an entire group can be larger,
$$
       \ell_i=\log|G_i|\le n_i^2\log q_i\le \mathfrak r w_i\le\mathfrak r^2.
$$

For $Y\le S$ and any module $X$ for $Y$ define
$$
 \begin{aligned}
 [X,Y]&=\operatorname{span}\{xy-x:x\in X,\ y\in Y\},&
 X^Y&=\{x:xy=x\text{ for all }y\in Y\},\\
 \operatorname{mov}_X(Y)&=\dim[X,Y]+\operatorname{codim}_X X^Y,&
 \operatorname{mov}_{\mathcal I}(Y)&=\sum_{i\in\mathcal I}\operatorname{mov}_{V_i}(Y).
 \end{aligned}
$$
Dimensions are over the field of the indicated space. Let
$$
  K^{\mathrm{lin}}_{\mathfrak r}(S)=
  \langle Y\le S:Y=[Y,Y],\ \operatorname{mov}_{\mathcal I}(Y)\le4\mathfrak r\rangle.
$$
Conjugation preserves the dimensions, so this subgroup is normal. The support used in $K_t(S)$ counts each active position once. The movement used here charges the dimensions of two subspaces at that position. It bounds the number of active positions, since a nontrivial action contributes at least one.

---

<a id="5_positions/5_frames::def::frames"></a>`def::frames` << [def::linear_positions](#5_positions/5_frames::def::linear_positions)

**Definition (Frames and two subgroups).**
A frame $\xi$ is an ordered list of at most $4\mathfrak r$ marked vectors or covectors, each carrying its position. Allow the empty frame. The spans at $i$ are $U_i\le V_i$ and $F_i\le V_i^*$. Put $A_i=\operatorname{ann}_{V_i}(F_i)$. For an element $h$ let $h_i$ be its local map. With $\perp$ denoting the annihilator in the dual, define
$$
\begin{aligned}
 S[\xi]&=\{h\in S:V_i(h_i-1)\subseteq U_i,\ A_i(h_i-1)=0\text{ for all }i\},\\
 L_\xi(S)&=\{h\in S:h\text{ fixes every mark of }\xi\}.
\end{aligned}
$$
Use the dual action $\lambda^h(v)=\lambda(vh_i^{-1})$ at $i$. The two conditions for $S[\xi]$ are pointwise fixation of $U_i^\perp$ and $A_i$. They define a subgroup. The row $L_\xi(S)$ fixes $U_i$ and $F_i$ pointwise. In particular an unmarked position must be trivial in $S[\xi]$ and is unrestricted by the marks in $L_\xi(S)$.

For fixed names use $L_\xi(S)$ and its pointwise stabilizers of one extra tuple of at most fourteen vectors in a single named space. The empty tuple imposes no extra condition. Allow all choices of the space and tuple. Thus a row consists of the frame and this extra test. Its images have the same form.

---

<a id="5_positions/5_frames::lem::frame_join"></a>`lem::frame_join` << [def::linear_positions](#5_positions/5_frames::def::linear_positions), [def::frames](#5_positions/5_frames::def::frames)

**Lemma (Constructing the join).**
The terminal derived groups of all $S[\xi]$ generate $K^{\mathrm{lin}}_{\mathfrak r}(S)$. Given explicit data of size $N$, computing this subgroup, listing all rows and computing one transversal per row in $S$ cost $2^{O(\mathfrak r^2)}N^{O(1)}$ bit operations in total. The number of row and coset pairs is at most $2^{O(\mathfrak r^2)}$.

**Proof.**

1. **Both inclusions.** Each terminal derived group is perfect. Its differences at $i$ belong to $U_i$ and its fixed space contains $A_i$. The sum of the dimensions of $U_i,F_i$ over the positions is at most the frame length. Conversely, for an eligible $Y$ mark bases of $[V_i,Y]$ and of the annihilator of $V_i^Y$. The total length is $\operatorname{mov}_{\mathcal I}(Y)$. Then $Y\le S[\xi]$, and perfection places $Y$ in every term of its derived series.

2. **Enumeration.** A vector or covector mark has at most $2k\,2^{\mathfrak r}$ possibilities. Summing over lengths from zero to $4\mathfrak r$ gives $2^{O(\mathfrak r^2)}$ frames. Add the vector and dual domains to the regular action, computing their generator permutations from the given matrices. Use point stabilizers on bases of the two annihilators to obtain $S[\xi]$. Use [sift](../2_groups/1_presentations.md#2_groups/1_presentations::lem::sift) and [maps](../2_groups/1_presentations.md#2_groups/1_presentations::lem::maps) to compute the terminal derived group and compress the accumulated generating list after each frame.

3. **Transversals.** Orbit search on the tuple of marks gives the index of its pointwise stabilizer and representatives. An extra vector tuple, including the choice of slot, costs at most $1+14k\,2^{14\mathfrak r}$ choices. There are no other position images to specify. Multiply these bounds, including the initial choice of frame. Polynomial work on the enlarged permutation data and all the stabilizer calculations fits the stated time. For $k=0$ the group is trivial and there is just the empty frame. $\blacksquare$

---

## A nonabelian quotient detected by a short tuple

<a id="5_positions/5_frames::lem::colors"></a>`lem::colors`

**Lemma (Two subsets).**
If $J\le\operatorname{Sym}(\Omega)$ maps onto a nonabelian simple group $T$, two subsets of $\Omega$ have common setwise stabilizer with proper image in $T$.

**Proof.**

1. **Reduction.** Induct on the degree. For several orbits the map factors through one of them by [normal_images](../2_groups/2_sections.md#2_groups/2_sections::lem::normal_images). In a transitive imprimitive group take the kernel $B$ on a nontrivial block system. If $B$ is killed, use induction on the block set and take the unions of the chosen blocks. Otherwise $B$ maps onto $T$. By the same normal-kernel argument in $B$ the map kills the kernel of its action on one block $\Delta$.

   In the setwise stabilizer $J_\Delta$ let $D$ fix $\Delta$ pointwise. Then $[D,B]\le D\cap B$, which maps trivially. The image of $D$ centralizes $T$, hence is trivial. Thus the induced action of $J_\Delta$ on $\Delta$ still maps onto $T$. Apply induction there. At least one chosen subset is nonempty, forcing any common stabilizer to preserve $\Delta$.

2. **Primitive groups.** Outside the natural alternating and symmetric actions, [BS](../references.md#references::ref::BS) gives a coloring with at most four individually distinguished colors and trivial color stabilizer. Encode the colors by two bits and take the two subsets of points with the corresponding bit set. In degrees at most four the whole permutation group is solvable.

   In higher degree a natural alternating group is simple, so a singleton suffices. A natural symmetric group has no such quotient. Its alternating subgroup would have to map isomorphically onto $T$, and the kernel would centralize that subgroup, whose centralizer is trivial by the supports of three-cycles. $\blacksquare$

---

<a id="5_positions/5_frames::lem::fourteen"></a>`lem::fourteen` << [3_algebra/1_fields::def::field_data](../3_algebra/1_fields.md#3_algebra/1_fields::def::field_data)

**Lemma (Fourteen vectors).**
Let $J\le\operatorname{GL}(V)$ over a finite field have a surjection $\psi:J\to T$ onto a nonabelian simple group. There is a tuple of at most fourteen ordinary vectors whose pointwise stabilizer has proper image under $\psi$.

**Proof.**

1. **Simple sections.** Regard $V$ as a prime-field space. This does not change its vectors. The common kernel on the factors of a composition flag is unitriangular and hence solvable, so $\psi$ kills it. By [normal_images](../2_groups/2_sections.md#2_groups/2_sections::lem::normal_images) the map factors through the action on some simple section. A tuple on this section lifts to the numerator because fixing a lift implies fixing its residue. It suffices to treat a faithful irreducible action.

2. **Systems of summands.** If the action is imprimitive, take a transitive system of direct summands of smallest possible dimension. The stabilizer image on one summand is primitive and irreducible. A proper nonzero invariant subspace would extend to an invariant direct sum by translation, and a finer system would extend to all summands. If $\psi$ kills the kernel on the summands, use [colors](#5_positions/5_frames::lem::colors) on their permutation image. For each of the two subsets take one vector with precisely that support. Fixing both vectors preserves each subset.

   Otherwise use the restriction-kernel argument of [colors](#5_positions/5_frames::lem::colors) on the direct summands. It gives a summand whose full stabilizer image maps onto $T$. Use the primitive case below on that summand. A separating tuple contains a nonzero vector, so its stabilizer in the whole group preserves the summand.

3. **The primitive case.** Choose an extension-field structure $E$ of maximum degree such that $J$ acts semilinearly. In the field reduction of [HLM](../references.md#references::ref::HLM), $J^\circ=J\cap\operatorname{GL}_E(V)$ is absolutely irreducible. An $E$-system of imprimitivity would also be one over the prime field. The quotient by $J^\circ$ is cyclic, so $J^\circ$ still maps onto $T$. If the tuple stabilizer $D$ in $J$ maps onto $T$, the same is true of $D\cap J^\circ$ by normality and the cyclic quotient. It therefore suffices to work in $J^\circ$.

   A strong base is a family of lines whose common stabilizer acts by scalars. If $J^\circ$ has a strong base of length at most fourteen, take nonzero representatives. The remaining scalars are central and killed by $\psi$. Otherwise apply the strong-base alternative of [HLM](../references.md#references::ref::HLM) to $J,J^\circ$.

   Over $E$ the linear group is in a tensor product with one factor having a strong base of length at most fourteen, and standard factors on fully deleted symmetric modules or natural classical modules over subfields. The corresponding alternating groups and stable derived classical groups occur in the generalized Fitting subgroup, in particular in the respective projections.

4. **Selecting a tensor factor.** The projective projections are well defined since two expressions of a nonzero pure tensor have proportional factors. Their common kernel consists of scalars, so $\psi|_{J^\circ}$ factors through one projective projection $R$ by [normal_images](../2_groups/2_sections.md#2_groups/2_sections::lem::normal_images). In the first factor use the given strong base. For any standard factor of dimension $e\le13$ use the $e$ basis lines and the line of their sum. They force any preserving matrix to be a scalar.

   In the larger standard factors $R$ has a nonabelian simple normal subgroup $S$ with solvable quotient and there is a line $\lambda$ with $1<S_\lambda<S$. On the fully deleted symmetric module use the projective image of the alternating group. The letter count is at least fifteen.

   The line of the difference of the first two basis vectors is fixed by a three-cycle on other letters and moved by a three-cycle changing just one of the two letters. The changed vector is still nonproportional modulo the constant vectors, as seen on the unchanged outside coordinates. Thus the alternating image is faithful by simplicity and its index is at most two.

   For a natural classical factor use the projective image of the stable derived subgroup of the classical group over the indicated subfield, in the notation of [HLM](../references.md#references::ref::HLM) and [DHM](../references.md#references::ref::DHM). This image is simple in dimension at least fourteen and the quotient is solvable by the derived series. It contains the natural action of $\operatorname{SL}_3$ on three coordinates, with the contragredient on their partners for a form.

   Indeed there are at least three hyperbolic pairs even in the nonsplit case, and the embedded group is perfect as in the matrix construction of [hyperbolic](../3_algebra/3_models.md#3_algebra/3_models::lem::hyperbolic). One elementary addition fixes the first coordinate line and another moves it. Extending the field preserves these two tests.

   Let $D$ be the kernel of $R\to T$. Since $R/S$ is solvable, $D$ cannot contain $S$, so $[D,S]\le D\cap S=1$.

   If $R_\lambda$ mapped onto $T$, then $R=R_\lambda D$ and every $R$-translate of $\lambda$ would be a $D$-translate. The stabilizer in $S$ would be the same throughout this orbit by commutation. This would make $S_\lambda$ normal in $S$, a contradiction. Hence this single line suffices.

   In all cases lift the selected lines to vectors by tensoring representatives with fixed nonzero vectors in the other factors. Fixing each resulting tensor preserves the chosen line, by proportionality of its factors. This completes the primitive case and hence the proof. $\blacksquare$

---

<a id="5_positions/5_frames::thm::frame_separation"></a>`thm::frame_separation` << [def::linear_positions](#5_positions/5_frames::def::linear_positions), [def::frames](#5_positions/5_frames::def::frames), [5_positions/2_lifts::def::lifts](2_lifts.md#5_positions/2_lifts::def::lifts)

**Theorem (Separation by frames).**
Let $P\le\prod_iG_i$ have lifts $s(g)$ modulo $A^\times$ as in [lifts](2_lifts.md#5_positions/2_lifts::def::lifts), on a space over any finite field. Let $Y\le P$ be perfect with $\operatorname{mov}_{\mathcal I}(Y)\le4\mathfrak r$. If $s(Y)\subseteq D_L$ for all the rows of [frames](#5_positions/5_frames::def::frames) in $P$, then $s(Y)\subseteq A^\times$.

**Proof.**

1. **Commutation.** Use the basis frame of $Y$ from [frame_join](#5_positions/5_frames::lem::frame_join) and put $L=L_\xi(P)$. For $y\in Y$ and $l\in L$, the image of $y_i-1$ lies in $U_i$, which $l_i$ fixes pointwise. The image of $l_i-1$ lies in $A_i=V_i^Y$ by the dual marks. Hence
   $$
     (y_i-1)(l_i-1)=(l_i-1)(y_i-1)=0.
   $$
   Thus $Y$ and $L$ commute in $P$.

2. **The tuple test.** Given $J\le L$ and a surjection $J\to T$ onto a nonabelian simple group, the separate projection kernels of $J$ have trivial intersection. By [normal_images](../2_groups/2_sections.md#2_groups/2_sections::lem::normal_images) the map factors through one projection. Use [fourteen](#5_positions/5_frames::lem::fourteen) there. The stabilizer of the chosen tuple in $J$ has proper image. Hence [commuting_orbits](2_lifts.md#5_positions/2_lifts::lem::commuting_orbits) applies. The reason we need only nonabelian simple images is that the quotient of $Y$ in its proof is perfect. Now [commuting_lifts](2_lifts.md#5_positions/2_lifts::lem::commuting_lifts) proves the assertion even when $Y$ meets $L$. $\blacksquare$

---

## Fixed heavy positions and moving light positions

<a id="5_positions/5_frames::def::induced"></a>`def::induced` << [def::linear_positions](#5_positions/5_frames::def::linear_positions), [5_positions/1_support::def::slots](1_support.md#5_positions/1_support::def::slots)

**Definition (Two bounds on a perfect subgroup).**
Allow the positions of [linear_positions](#5_positions/5_frames::def::linear_positions) to move as in [slots](1_support.md#5_positions/1_support::def::slots), with the fields, spaces and faithful local matrix groups constant on each type. A letter has the trivial local group on a one-dimensional binary space. For an integer $u\ge\max(5,k)$ put
$$
  \lambda_u=\lceil\log(u+2)\rceil,\qquad
  \mathcal H=\{i:w_i\ge\lambda_u\},\qquad
  \mathcal L=\mathcal I\setminus\mathcal H .
$$
Assume $\mathfrak r\ge\lambda_u$ in addition to its previous bounds. We call the positions in $\mathcal H$ heavy and those in $\mathcal L$ light. Throughout this calculation $S$ fixes every heavy position as a name. Set $W_H=W(\mathcal H)$ and $W_L=W(\mathcal L)$.

For each light type $\tau$ let $V_\tau=\bigoplus_{i\in\tau}V_i$ with the action by local arrows followed by permutation of the summands. For $Y\le S$ put
$$
  g_H(Y)=\sum_{i\in\mathcal H}\operatorname{mov}_{V_i}(Y),\qquad
  g_L(Y)=\sum_\tau\operatorname{mov}_{V_\tau}(Y),\qquad
  a_L(Y)=|\mathcal L\cap\operatorname{supp}(Y)|.
$$
Here a light position contributes to the support if it moves or if it is fixed with some nonidentity local arrow. A perfect subgroup $Y\le S$ is eligible if it satisfies **both** inequalities
$$
                  g_H(Y)\le 4\mathfrak r,\qquad
                  a_L(Y)\le t,\qquad t=12\mathfrak r\lambda_u^2.
$$
Write $K$ for the subgroup generated by all eligible $Y$. Conjugation preserves both quantities, so $K\trianglelefteq S$.

---

<a id="5_positions/5_frames::lem::mobile"></a>`lem::mobile` << [def::induced](#5_positions/5_frames::def::induced), [def::frames](#5_positions/5_frames::def::frames)

**Lemma (Light support and construction of the join).**
For every subgroup $Y\le S$ one has $a_L(Y)\le2g_L(Y)$. With explicit data of size $N$ one can compute generators of $K$ in $2^{O(\mathfrak r^2+u)}N^{O(1)}$ bit operations.

**Proof.**

1. **Moving summands.** Split each $V_\tau$ over the position orbits of $Y$. Movement is additive on invariant direct sums. On an orbit of length $h\ge2$ with local dimension $n$, a fixed vector is determined by its value in one summand. Its fixed space therefore has codimension at least $(h-1)n\ge h/2$. A fixed position with a nonidentity arrow contributes at least one. Sum over the orbits.

2. **The two conditions together.** Enumerate every light subset $I$ with $|I|\le t$ and every heavy frame $\xi$ of length at most $4\mathfrak r$. Inside $S$ require trivial action on all light positions outside $I$ and impose the two conditions defining $S[\xi]$ on the heavy positions alone. Compute the terminal derived subgroup of this intersection. Its light support is contained in $I$, and its heavy movement is bounded by the frame length as in [frame_join](#5_positions/5_frames::lem::frame_join). Thus it is eligible.

   Conversely, take $I$ to be the light support of an eligible $Y$ and use the basis frame of its heavy action from [frame_join](#5_positions/5_frames::lem::frame_join). Then $Y$ lies in this intersection and hence in its terminal derived subgroup by perfection. Accumulating the derived subgroups gives exactly $K$. Intersecting the conditions before taking commutators keeps any dependence between the two actions.

3. **Cost.** There are at most $2^k$ subsets and $2^{O(\mathfrak r^2)}$ frames. Use the regular domains for the light tests and the vector and dual domains for the heavy tests. Apply [sift](../2_groups/1_presentations.md#2_groups/1_presentations::lem::sift) and [maps](../2_groups/1_presentations.md#2_groups/1_presentations::lem::maps), compressing the generators after each addition. Since $k\le u$, this gives the asserted bound, including when either family is empty. $\blacksquare$
