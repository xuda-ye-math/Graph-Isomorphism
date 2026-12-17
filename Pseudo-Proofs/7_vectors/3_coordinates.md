---
namespace: 7_vectors/3_coordinates
imports:
  - ../2_groups/1_presentations.md
  - ../2_groups/2_sections.md
  - ../2_groups/3_services.md
  - ../2_groups/5_compact.md
  - ../3_algebra/2_solvable.md
  - ../3_algebra/3_models.md
  - ../3_algebra/5_linear.md
  - ../3_algebra/8_orthogonal.md
  - ../5_positions/3_batches.md
  - ../6_auxiliary/19_light.md
  - ../6_auxiliary/20_scalar.md
  - 1_slots.md
  - 2_alternating.md
---

# Fourth powers and the coordinate groups

We match the fourth tensor powers by a table of coordinates. The genuine scalar action is retained when moving between coordinates. Only the intermediate line problem uses a projective group.

## Defining the labels

<a id="7_vectors/3_coordinates::def::leaf"></a>`def::leaf` << [7_vectors/1_slots::def::chief_algebras](1_slots.md#7_vectors/1_slots::def::chief_algebras), [7_vectors/1_slots::def::transport_data](1_slots.md#7_vectors/1_slots::def::transport_data), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes)

**Definition (Homogeneous coordinates).**
Use a homogeneous node of dimension $m$ over a finite field $E$, with genuine linear action $\rho$ of a section $H$ as in [transport_data](1_slots.md#7_vectors/1_slots::def::transport_data). We call the individual nonabelian tensor positions of [simple_slots](1_slots.md#7_vectors/1_slots::prop::simple_slots) slots. The dimension of a slot is denoted by $h$. The associated factor is a nonabelian simple group $T$. At every dimension compress all slots with $T\simeq A_j$, $j\ge7$. The other slots have one label in the first two algorithms. The last algorithm refines some of these labels. We use the same original list of slots in all three cost estimates.

We allow the working field extension of degree at most $m$ from [common_field](1_slots.md#7_vectors/1_slots::lem::common_field).

For each slot take the automorphism image $J$ of its stabilizer on $T$, identifying slots in one chief layer by chosen transporters. Thus $\operatorname{Inn}(T)\le J\le\operatorname{Aut}(T)$, since the simple direct factor itself gives the inner automorphisms. The associated projective module of $T$ is faithful and absolutely simple by [projective_section](1_slots.md#7_vectors/1_slots::lem::projective_section) and [simple_slots](1_slots.md#7_vectors/1_slots::prop::simple_slots). In particular its lifts span the entire matrix algebra. The projective action of the stabilizer on the slot factors through $J$. The product of the slot dimensions is at most $m$.

---

<a id="7_vectors/3_coordinates::lem::labels"></a>`lem::labels` << [def::leaf](#7_vectors/3_coordinates::def::leaf)

**Lemma (The first separating family of coordinates).**
There is a constructible injection
$$
              V^{\otimes4}\ \longrightarrow\
                   \bigoplus_{\alpha\in\mathcal A}W_\alpha
$$
on the working extension field, with surjective coordinate maps $\pi_\alpha$. The group $H$ permutes the labels and transports their kernels. There are at most $m^{132}$ labels, total dimension at most $m^{136}$ and at most $m^{264}$ ordered label pairs. The maps between coordinates induced by $\rho(g)^{\otimes4}$ are computable genuine linear maps and compose exactly.

**Proof.**

1. **Coordinate maps.** Use [tensor_factors](1_slots.md#7_vectors/1_slots::lem::tensor_factors) and group the four copies of each factor together. If $d_i=1$, take the whole one-dimensional fourth power as a single line. For an abelian chief factor with $d_i>1$ use the basis of permuted lines on the fourth power given by [isotropic_plane](1_slots.md#7_vectors/1_slots::lem::isotropic_plane), all over the common field. Use the projections onto this direct sum, indexing even zero components of the particular vector being transported. The total number of abelian line labels is at most $m^4$.

   Identify each alternating slot $T$ with $j\ge7$ on its natural letters by [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic). Then $A_j\le J\le S_j$. In each of the four copies use the same quotient maps from [quotients](2_alternating.md#7_vectors/2_alternating::cor::quotients), transported by the fixed identifications between slots. Hence the slot label is an ordered quadruple $(B_1,B_2,B_3,B_4)$ of $u$-subsets. The remaining slots have a single label with the identity projection.

2. **Tensoring the injections.** Tensoring these injections and distributing over the direct sums gives the claimed map. Every coordinate is surjective by tensoring surjective maps over a field. By [short](2_alternating.md#7_vectors/2_alternating::prop::short) the four labels at a compressed slot contribute at most $h^{128}$ choices. Multiplying and using $\prod h\le m$ gives $m^{132}$. Each $W_\alpha$ has dimension at most $m^4$ by surjectivity. This gives all the stated counts.

   For the injection, choose a linear left inverse for each combined map into its direct sum. Their tensor product is a left inverse for the tensor of the combined maps. Distributing the tensor across sums is then just a change of coordinates. The separate counts are $m^4$ from the abelian lines and $\prod h^{128}\le m^{128}$ from the compressed slots. Hence there are at most $m^{132}$ labels. Multiplying by $m^4$ gives the total dimension, and squaring the label count gives the pair count.

   The action on each component transports its kernel under the specified label change. For tensor products of surjections the kernel is the sum of the spaces with one factor in the corresponding kernel, as seen in adapted bases. Thus the full action transports $\ker\pi_\alpha$ to $\ker\pi_{\alpha^g}$. Let $D_{\alpha,g}$ denote the induced map. It is characterized by

   $$
                \pi_\alpha D_{\alpha,g}
                     =\rho(g)^{\otimes4}\pi_{\alpha^g}.
   $$

   To compute it apply any linear section of $\pi_\alpha$, then the genuine map $\rho(g)^{\otimes4}$, then $\pi_{\alpha^g}$. The result is independent of the section by the kernel condition. Applying the displayed identity twice gives $D_{\alpha,g}D_{\alpha^g,h}=D_{\alpha,gh}$ since $\pi_\alpha$ is surjective. This construction retains the scalar which could be lost by multiplying arbitrary projective slot lifts. $\blacksquare$

---

<a id="7_vectors/3_coordinates::def::projections"></a>`def::projections` << [def::leaf](#7_vectors/3_coordinates::def::leaf)

**Definition (Permitted coordinate families).**
Start with [labels](#7_vectors/3_coordinates::lem::labels). One may retain that family unchanged. Alternatively, on whole types of nonalternating slots and small alternating exceptions, replace the identity on a slot's fourth tensor power by a family of surjections onto lines. Keep all other maps. Use the distinct kernels as local labels and choose one map for each kernel.

Require these kernels to have zero intersection at the slot and to be permuted by all slot arrows, including those between different copies. A scalar change of a lift preserves every kernel. Hence the action on these labels respects composition. Form all products of the local labels and use the induced **genuine** linear arrows on the outputs.

In either case require at most $(m+2)^{O(1)}$ labels, including the labels with zero coordinate, and construction in $(\mathfrak q_d N)^{O(1)}$ bit operations. A family comes with the projections, their sections and the action of the given generators on labels. The unaltered family meets these requirements by [labels](#7_vectors/3_coordinates::lem::labels) and [split_cost](1_slots.md#7_vectors/1_slots::cor::split_cost). Existence of a useful refinement is a separate question.

---

<a id="7_vectors/3_coordinates::lem::refined"></a>`lem::refined` << [def::leaf](#7_vectors/3_coordinates::def::leaf), [def::projections](#7_vectors/3_coordinates::def::projections), [3_algebra/5_linear::def::dual](../3_algebra/5_linear.md#3_algebra/5_linear::def::dual)

**Lemma (Refinement in different characteristics).**
For the final algorithm one can refine the coordinate family of [labels](#7_vectors/3_coordinates::lem::labels) as in [projections](#7_vectors/3_coordinates::def::projections) to $(m+2)^{O(1)}$ labels, still with surjective projections, joint injectivity and genuine composing arrows. Among nonalternating slots and the small alternating exceptions, each slot left with its whole fourth tensor space has either a certificate $\log|T|=O(\log\mu(T))$ or a classical model in the working characteristic $p$. The construction costs $(\mathfrak q_d N)^{O(1)}$ bit operations.

**Proof.**

1. **One choice for an entire type.** At a slot outside the compressed alternating family, construct the simple group table, the stabilizer image $J$ and the projective matrices of its elements by [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic) and [simple_slots](1_slots.md#7_vectors/1_slots::prop::simple_slots). Each list has length $(\mathfrak q_d N)^{O(1)}$ by [letters](../2_groups/3_services.md#2_groups/3_services::lem::letters) and [GK](../references.md#references::ref::GK). Apply [models](../3_algebra/3_models.md#3_algebra/3_models::prop::models) to a representative of each type. Include dimensions below twenty in the bounded-rank certificate by [families](../3_algebra/3_models.md#3_algebra/3_models::lem::families). If there is a certificate or the defining prime equals $p$, keep the identity projection.

   In the remaining case the model has natural dimension at least twenty and defining prime different from $p$. Its original slot space $X_v$ of dimension $h_v$ satisfies [dual](../3_algebra/5_linear.md#3_algebra/5_linear::def::dual), also after extension to the common field by absolute simplicity. Use [fourth](../3_algebra/8_orthogonal.md#3_algebra/8_orthogonal::cor::fourth). Choose one nonzero functional for each of the rational lines in the fourth dual. Label the projection $X_v^{\otimes4}\to E$ by its kernel, with $E$ here the working field.

   Nonzero functionals with equal kernels are proportional. Use the same family in all equivalent slots via the fixed transporters. A transition reduced by the two identifications belongs to $J$. Its contragredient fourth tensor therefore sends a label to another label even on an outer arrow. Scalar ambiguity in the identifications has no effect.

2. **All coordinates.** These new maps are onto and their common kernel is zero since the functionals span. Tensor with the old maps on the other factors. For some absolute $C$ the extra number of choices satisfies
   $$
      \prod_{v\ {\rm refined}}(h_v+2)^C
               \le\prod_{v\ {\rm refined}}h_v^{2C}\le m^{2C}.
   $$
   Here every $h_v\ge2$ and the product uses the original dimensions. Thus the number of labels, its square, and the total dimension are polynomial in $m+2$. Keep every label, regardless of the coordinate of the input vector and regardless of the orbit of its chosen functional. All list constructions, tensor matrices and normalizations take the stated time by [common_field](1_slots.md#7_vectors/1_slots::lem::common_field) and [split_cost](1_slots.md#7_vectors/1_slots::cor::split_cost).

3. **Arrows.** The proof of [labels](#7_vectors/3_coordinates::lem::labels) applies to these tensor products of surjections. Explicitly, each local action sends the selected kernel to the kernel at its image, and permutations of slots send the corresponding summands of the full kernel to their target summands. For the genuine fourth tensor, surjectivity gives unique arrows
   $$
       \pi_\alpha D_{\alpha,g}=\rho(g)^{\otimes4}\pi_{\alpha^g},
       \qquad D_{\alpha,g}D_{\alpha^g,h}=D_{\alpha,gh}.
   $$
   Compute them using a linear section of the source projection. This retains any multiplier from normalizing the new functional. $\blacksquare$

---

## Extending to a full product

<a id="7_vectors/3_coordinates::def::atoms"></a>`def::atoms` << [def::leaf](#7_vectors/3_coordinates::def::leaf), [def::projections](#7_vectors/3_coordinates::def::projections)

**Definition (Formal groups at one label).**
Use any family of [projections](#7_vectors/3_coordinates::def::projections). Fix one coordinate label $\alpha$. Omit the slots projected to single lines by the refinement from the formal group. Continue to keep them in the label and in every genuine arrow. In a compressed slot $v$ put
$$
                     R_v=B_1\cup B_2\cup B_3\cup B_4,\qquad s_v=|R_v|.
$$
The membership patterns in the four ordered subsets partition $R_v$ into at most fifteen nonempty atoms. The complement of $R_v$ is an additional possible atom. From the stabilizer in $J$ of the ordered quadruple take the image on $R_v$ together with the sign on its complement, omitting that sign for a complement of size at most one. Call this the formal group of the slot. At any remaining whole slot outside the natural alternating family use $J$ itself.

Group the retained slots by their original chief layer and, when compressed, by the $J$-orbit of the ordered quadruple. In each type allow all the formal groups independently and all permutations of those slots. Denote by $P_\alpha$ the product of the resulting wreath products. Represent the formal group of a compressed slot on $R_v$ and at most two sign points. For another slot use a faithful model of $J$, for instance its regular domain when listed. Include a dummy point whenever the domain would be empty. This keeps a permutation of slots visible even when their local groups are trivial.

---

<a id="7_vectors/3_coordinates::lem::formal"></a>`lem::formal` << [def::atoms](#7_vectors/3_coordinates::def::atoms), [5_positions/3_batches::def::projective](../5_positions/3_batches.md#5_positions/3_batches::def::projective)

**Lemma (Projective ambient action).**
The actual stabilizer $H_\alpha$ has a computable homomorphism into $P_\alpha$, and its projective action on $W_\alpha$ factors through the restriction of a computable projective action of $P_\alpha$. Within a compressed slot its formal group contains the alternating groups on all atoms in $R_v$ independently and has order at most $2s_v!$. Lifts on disjoint sets of slots commute.

**Proof.**

1. **Stabilizer.** The stabilizer of the ordered quadruple in $J$ permutes the letters of each atom. Its kernel on the formal data is the alternating group on the complement. That subgroup is contained in the complementary alternating group for each $B_i$, so it acts projectively trivially on all four quotients by [quotients](2_alternating.md#7_vectors/2_alternating::cor::quotients). Thus the projective maps descend. The formal group includes the independent even permutations within all atoms of $R_v$ and has at most $s_v!$ permutations there and at most two sign values.

   A letter of $R_v$ has a nonzero membership vector in $\{0,1\}^4$, so there are at most $2^4-1$ atoms inside $R_v$. An even permutation supported on one atom stabilizes all four subsets and belongs to $J$ also when $J=A_j$. Such permutations on different atoms have disjoint supports. Fixing $R_v$ pointwise and requiring an even permutation on the complement leaves precisely the alternating group there, including the trivial group for a complement of size zero, one or two.

2. **Identifications.** Identify copies of $T$ by [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic). In a compressed slot use the generators of $J$ to search on the ordered quadruples. There are at most $h^{128}$ by [labels](#7_vectors/3_coordinates::lem::labels). Save a transporter from each quadruple to its orbit representative and generators for its stabilizer. The induced identifications on all four quotient spaces are valid projectively. In particular the slots of a fixed type are identified with the same tensor of four quotient spaces, regardless of their actual source labels. This includes the parity restriction when $J=A_j$.

   With these choices, every transition between slots in a type is induced by a stabilizer of the representative quadruple, since the fixed identifications can first be undone and then reapplied. The permutations on the sets $R_v$ and the signs compose by the ordinary group law. At all remaining whole positions the transition homomorphism follows directly from [simple_slots](1_slots.md#7_vectors/1_slots::prop::simple_slots). The omitted positions form a union of entire original types. No surviving position can be sent to an omitted one.

3. **Tensor product action.** On each type use the tensor product of the local projective maps together with the ordinary tensor permutations. Changing any lift changes the whole tensor map by a scalar. Commuting disjoint lifts can be chosen to act on disjoint tensor factors, so all lifts there commute. The stabilizer permutes the abelian lines as prescribed, so on the one line chosen by the full label the abelian part is scalar.

   For the omitted slots the action of $g\in H_\alpha$ is a permutation of one-dimensional outputs together with local maps between them. In chosen bases each such map multiplies by a scalar $c_{v,g}$. On their tensor product a permutation takes the unit basis tensor to the unit basis tensor, so the whole action multiplies by $\prod_v c_{v,g}$. Reordering the factors to put this line first changes no sign.

   Consequently the projective map of $D_{\alpha,g}$ is exactly the tensor permutation and the local maps on the retained factors. The image of $H_\alpha$ in $P_\alpha$ keeps all their correlations. The kernel can act by a scalar on $W_\alpha$ and will be restored before vector equality. Use the sections supplied with [projections](#7_vectors/3_coordinates::def::projections) to compute the genuine arrows, even if there are no retained positions. $\blacksquare$

---

## The price of restricting a label stabilizer

<a id="7_vectors/3_coordinates::def::profile"></a>`def::profile` << [def::leaf](#7_vectors/3_coordinates::def::leaf), [def::atoms](#7_vectors/3_coordinates::def::atoms), [2_groups/5_compact::def::minimum](../2_groups/5_compact.md#2_groups/5_compact::def::minimum)

**Definition (Original slots and cutoff).**
Let $\mathcal V$ be the list of simple slots of the homogeneous module, with repetitions, before forming its fourth power. Use
$$
       \Sigma=\sum_{v\in\mathcal V}\log\mu(T_v),\qquad
       \rho_*=\lceil\log(d+2+\lceil\log m\rceil)\rceil.
$$
The sum measures the original factors. The cutoff $\rho_*$ is used in the first two algorithms and is computed from the dimension and the degree parameter. It is independent of the particular coordinate $\alpha$. Write $A_\alpha$ for the image of $H_\alpha$ in $P_\alpha$.

---

<a id="7_vectors/3_coordinates::prop::initial"></a>`prop::initial` << [def::profile](#7_vectors/3_coordinates::def::profile), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes), [5_positions/3_batches::def::mixed](../5_positions/3_batches.md#5_positions/3_batches::def::mixed), [6_auxiliary/19_light::def::widths](../6_auxiliary/19_light.md#6_auxiliary/19_light::def::widths)

**Proposition (A common first restriction).**
For the family of [labels](#7_vectors/3_coordinates::lem::labels) there is a subgroup $P_\alpha^0\le P_\alpha$ such that $A_\alpha^0=A_\alpha\cap P_\alpha^0$ has index at most $m^{198}$ in the actual image. Put
$$
              u=\max\bigl(d,\lceil\sqrt{\lceil\log m\rceil}\rceil\bigr).
$$
The action of $P_\alpha^0$ is a mixed action of [mixed](../5_positions/3_batches.md#5_positions/3_batches::def::mixed) with
$$
                 D_0\le129\log m\le u^{10},\qquad
                 \ell_v\le10^5 r_u^2 .
$$
The position image of $A_\alpha^0$ lies in $\Gamma_d\subseteq\Gamma_u$. The construction, including a right transversal in the actual image, takes $(\mathfrak q_d N)^{O(1)}$ bit operations without external requests.

**Proof.**

1. **Long unions of letters.** In a compressed slot $v$, write $u_v$ for the size of one of the four sets and $h_v$ for the original dimension. By [short](2_alternating.md#7_vectors/2_alternating::prop::short) and [simple_slots](1_slots.md#7_vectors/1_slots::prop::simple_slots),
   $$
             s_v\le4u_v\le128\log h_v,\qquad
             \sum_{v\ {\rm compressed}}s_v\le128\log m,\qquad
             |\mathcal V|\le\log m .
   $$
   The slots with $s_v>\rho_*$ are a union of types. Fix these slots individually. For their number $l$ we have $l\rho_*\le128\log m$ and $l\le\log m$. Hence for $l>0$,
   $$
                    \log(l!)\le l\log l\le l\rho_*\le128\log m .
   $$
   For $l=0$ this cost is zero.

   At each fixed slot keep the alternating groups on the atoms in $R_v$ of size at least five and require identity elsewhere, including on the sign points. The product is available by [formal](#7_vectors/3_coordinates::lem::formal). The index is at most $2(4!)^{15}<2^{70}$ since an atom costs at most two for parity or at most $4!$ for its full permutation. Leave all other slots unchanged. These choices define $P_\alpha^0$, and
   $$
         [A_\alpha:A_\alpha^0]\le[P_\alpha:P_\alpha^0]
                              \le l!\,2^{70l}\le m^{198}.
   $$
   Membership is an explicit test of the slot permutation, the atoms and the signs. Search for the right cosets in $A_\alpha$ using $g(g')^{-1}\in P_\alpha^0$ for equality of cosets. Find subgroup generators by the same search. The relations among slots in the actual group are retained.

2. **The remaining positions.** Use the letters of each retained atom as one letter set. For a short union or a slot outside the natural alternating family take one local position. Allow all permutations of such positions within a type. Thus the letters contribute at most $128\log m$ and the other positions at most $\log m$. The inequality $129\log m\le u^{10}$ follows from $\log m\le u^2$ and $u\ge5$. The position image is a section of $H$, so [section](../2_groups/1_presentations.md#2_groups/1_presentations::lem::section) gives the asserted class bound.

   For a short union the log order is at most $1+\log(s_v!)\le1+\rho_*^2$ by [formal](#7_vectors/3_coordinates::lem::formal). Since $d+2+\lceil\log m\rceil\le(u+2)^2$, we have $\rho_*\le2r_u$. For the other local groups $\log|J|\le2\log|T|\le1024r_d^2$ by [outer](../2_groups/2_sections.md#2_groups/2_sections::lem::outer) and [letters](../2_groups/3_services.md#2_groups/3_services::lem::letters). Thus we meet both size requirements of [widths](../6_auxiliary/19_light.md#6_auxiliary/19_light::def::widths) with $u$ in place of $d$.

3. **Constructing the lists.** Lift three-cycles on the retained atoms to the stabilizer of the ordered quadruple. For a short union or another local position list its formal group on a regular domain. In the short case
   $$
            \rho_*^2=O(r_d^2+\log^2(2+\log m))=O(r_d^2+\log(m+2))
   $$
   by [absorb](../2_groups/1_presentations.md#2_groups/1_presentations::lem::absorb). The logarithm of every other local order is $O(r_d^2)$. The dimension $m$ is polynomial in the original input by [split_cost](1_slots.md#7_vectors/1_slots::cor::split_cost). This gives the asserted cost for all the lists and the orbit searches of [formal](#7_vectors/3_coordinates::lem::formal). Disjoint local actions retain commuting lifts. For $m=1$ there are no positions and the index is one. $\blacksquare$

---

## An independent restriction for the refined labels

<a id="7_vectors/3_coordinates::prop::reduce"></a>`prop::reduce` << [def::profile](#7_vectors/3_coordinates::def::profile), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes), [6_auxiliary/20_scalar::def::linear_mixed](../6_auxiliary/20_scalar.md#6_auxiliary/20_scalar::def::linear_mixed)

**Proposition (Reduction of a refined coordinate stabilizer).**
For a label of [refined](#7_vectors/3_coordinates::lem::refined) there are a subgroup $P_\alpha^1\le P_\alpha$ and a surjection $\theta:\widehat G\to P_\alpha^1$ from a scalar input group as in [linear_mixed](../6_auxiliary/20_scalar.md#6_auxiliary/20_scalar::def::linear_mixed). Put
$$
 \begin{aligned}
     A_\alpha^1&=A_\alpha\cap P_\alpha^1,\qquad
          \widetilde A_\alpha=\theta^{-1}(A_\alpha^1),\\
     u_\star&=\max(64,129\lceil\log(m+2)\rceil),\qquad
          \lambda_\star=\lceil\log(u_\star+2)\rceil .
 \end{aligned}
$$
Use $u=u_\star$ and the least admissible $\mathfrak r$. Then
$$
 \begin{aligned}
     k&\le129\log m\le u_\star,\qquad
     \mathfrak r=O(r_d+\log(2+\log(m+2))),\\
     \log[A_\alpha:A_\alpha^1]+W&=O(\log m+\Sigma).
 \end{aligned}
$$
Each local group list, generator map, compressed subgroup and individual transversal representative has size $(\mathfrak q_d N)^{O(1)}$. The construction, including a transversal in the actual image, takes $2^{O(\log m+\Sigma)}(\mathfrak q_d N)^{O(1)}$ bit operations without external requests.

**Proof.**

1. **Cutoff in the alternating family.** Start on the original slots with the refined projections. As in [initial](#7_vectors/3_coordinates::prop::initial),
   $$
             \sum_{v\ {\rm compressed}}s_v\le128\log m,\qquad
             |\mathcal V|\le\log m.
   $$
   Fix individually the compressed slots with $s_v+2\ge\lambda_\star$. This is a union of types. If there are $l>0$ such slots, then $l(\lambda_\star-2)\le128\log m$ and $\log l\le\lambda_\star$. Hence
   $$
       \log(l!)\le l\lambda_\star
                 \le128\log m+2l=O(\log m).
   $$
   For $l=0$ the index is one. At each fixed slot keep the alternating groups on the atoms of size at least five in $R_v$, fixing the other atoms there and the sign points. They are available independently in the formal image. Each fixed slot costs at most $2(4!)^{15}$ in index as in [initial](#7_vectors/3_coordinates::prop::initial). Use the retained letters as positions of weight one.

2. **The other alternating slots.** Keep their entire formal groups and the permutations of slots within types. Use binary permutation matrices on $s_v+2$ points, including two points for the complement sign, fixed if the sign is absent. This works also when $s_v=0$. Each weight $s_v+2$ is strictly less than $\lambda_\star$, so the position is light even for $p\ne2$. Their total weight is $O(\log m)$. Each log order is at most $1+\log(s_v!)=O(\lambda_\star^2)=O(\log(m+2))$. List these groups directly.

3. **Remaining whole slots.** The refined one-dimensional outputs are already absent from the formal image by [formal](#7_vectors/3_coordinates::lem::formal). Keep the permutations within each remaining type. For a certified small group restrict $J$ to the identity at log index at most $2\log|T|=O(\log\mu(T))$ by [GK](../references.md#references::ref::GK). Use a trivial group of weight one on a binary line. Its position still carries the actual tensor factor under a slot permutation and is light.

   Otherwise the degree-$s$ classical model for this type has defining prime $p$. Restrict $J$ to the inners at index at most $3\log\mu(T)$ by [small_action](../2_groups/5_compact.md#2_groups/5_compact::lem::small_action). Use the cover $\widetilde T\le\operatorname{GL}_s(Q)$ of [models](../3_algebra/3_models.md#3_algebra/3_models::prop::models). The field size is a power of $p$, the list length is at most $|T|^{64}$ and
   $$
                 s\lceil\log Q\rceil=O(\log\mu(T))=O(r_d).
   $$
   The latter bound uses $\mu(T)\le d$. Use the same identification on every copy. In particular **all heavy positions have defining prime $p$**. The field on the module being compared is unchanged.

4. **The actual subgroup.** These restrictions in the independent formal group define $P_\alpha^1$. With all permutations retained in one type, the cost of replacing its local $J$ by $J_0$ is exactly $[J:J_0]$ per slot in the ambient index. Thus
   $$
             [A_\alpha:A_\alpha^1]\le[P_\alpha:P_\alpha^1]
                                  \le2^{O(\log m+\Sigma)} .
   $$
   Test membership in $P_\alpha^1$ by the slot permutations, atom actions, signs and listed subgroups. Search for right cosets in $A_\alpha$, testing equality of $A_\alpha^1 g$ and $A_\alpha^1 g'$ by $g(g')^{-1}\in P_\alpha^1$. Schreier generators give $A_\alpha^1$. This retains all relations among actual positions.

5. **The full inverse image.** Take the product of alternating groups and local wreath products just constructed. The local cover maps and unchanged permutations give the surjection $\theta$ since the maps agree within each type. Lift the generators of $A_\alpha^1$ and include generators for the whole kernel independently at each position.

   These generate $\widetilde A_\alpha$, since any two lifts of a word differ by a kernel element. Pull the projective action of [formal](#7_vectors/3_coordinates::lem::formal) back along $\theta$. Disjoint local lifts still commute on disjoint tensor slots. Between retained atoms of the same slot scalar commutators vanish by perfection as in [products](../5_positions/3_batches.md#5_positions/3_batches::lem::products).

   The number of local positions is at most $\log m$ and the number of letters at most $128\log m$. We have bounded their total weight by $O(\log m+\Sigma)$ and each individual weight by $O(r_d+\lambda_\star)$. This proves the parameter bounds, also for the empty list when $m=1$. All operations per coset are polynomial in the indicated lists by [sift](../2_groups/1_presentations.md#2_groups/1_presentations::lem::sift), and only the actual transversal need be scanned. $\blacksquare$

---

<a id="7_vectors/3_coordinates::lem::coordinate"></a>`lem::coordinate` << [def::profile](#7_vectors/3_coordinates::def::profile), [6_auxiliary/20_scalar::def::linear_mixed](../6_auxiliary/20_scalar.md#6_auxiliary/20_scalar::def::linear_mixed)

**Lemma (Exact coordinate entries).**
For [refined](#7_vectors/3_coordinates::lem::refined), given two fourth powers and an ordered pair of labels, one can compute the whole coset carrying the first label and its coordinate vector to the second label and its coordinate vector. This uses at most $[A_\alpha:A_\alpha^1]$ scalar transports for the source label $\alpha$, with the data and additional cost of [reduce](#7_vectors/3_coordinates::prop::reduce). There are no external intersection requests.

**Proof.**

1. **Label.** Find an actual label transporter $z$ by orbit search, failing if unreachable. Move the target coordinate back by the inverse genuine map $D_{\alpha,z}$ of [refined](#7_vectors/3_coordinates::lem::refined). Now work in $H_\alpha$. If both vectors vanish use this whole group. A single zero gives failure. Otherwise pass to the two lines.

2. **Image and cover.** For a right coset $A_\alpha^1 r$ from [reduce](#7_vectors/3_coordinates::prop::reduce), move the target line back by the inverse of any matrix representing the projective action of $r$. Solve the scalar problem in $\widetilde A_\alpha$. A member succeeds exactly when its image under $\theta$ takes the source line to this translated line.

   Every possible image has a lift, and **all** lifts of one image give the same line. Project the returned coset by $\theta$ and append $r$. The union is exactly the line transporter in $A_\alpha$. Combine by [cosets](../2_groups/1_presentations.md#2_groups/1_presentations::lem::cosets). Pull the full result back to $H_\alpha$, including the kernel of $H_\alpha\to A_\alpha$ by [maps](../2_groups/1_presentations.md#2_groups/1_presentations::lem::maps). This includes elements acting only on the omitted outputs.

3. **Scalar.** Use [line](../3_algebra/2_solvable.md#3_algebra/2_solvable::lem::line) on this coset with the genuine matrices $D_{\alpha,g}$. These matrices compose exactly, so this retains precisely the required vectors, including when a member in the formal kernel changes a scalar. Append $z$ on the right. Compress the resulting entry on the original cover. $\blacksquare$
