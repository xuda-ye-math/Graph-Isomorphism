---
namespace: 6_vectors/3_coordinates
imports:
  - ../1_groups/1_presentations.md
  - ../1_groups/3_services.md
  - ../2_algebra/2_solvable.md
  - ../4_positions/3_batches.md
  - 1_slots.md
  - 2_alternating.md
---

# Fourth powers and small local groups

We match the fourth tensor powers by a table of coordinates. The genuine scalar action is retained when moving between coordinates. Only the intermediate line problem uses a projective group.

## Defining the labels

<a id="6_vectors/3_coordinates::def::leaf"></a>`def::leaf` << [6_vectors/1_slots::def::chief_algebras](1_slots.md#6_vectors/1_slots::def::chief_algebras), [6_vectors/1_slots::def::transport_data](1_slots.md#6_vectors/1_slots::def::transport_data), [1_groups/3_services::def::sizes](../1_groups/3_services.md#1_groups/3_services::def::sizes)

**Definition (Homogeneous coordinates).**
Use a homogeneous node of dimension $m$ over a finite field $E$, with genuine linear action $\rho$ of a section $H$ as in [transport_data](1_slots.md#6_vectors/1_slots::def::transport_data). We call the individual nonabelian tensor positions of [simple_slots](1_slots.md#6_vectors/1_slots::prop::simple_slots) slots. The dimension of a slot is denoted by $h$. The associated factor is a nonabelian simple group $T$. When $\log m\le d^5$ compress each slot of type $T\simeq A_j$ with $j\ge7$. When $\log m>d^5$ leave all slots uncompressed. We allow the working field extension of degree at most $m$ from [common_field](1_slots.md#6_vectors/1_slots::lem::common_field).

For each slot take the automorphism image $J$ of its stabilizer on $T$, identifying slots in one chief layer by chosen transporters. Thus $\operatorname{Inn}(T)\le J\le\operatorname{Aut}(T)$, since the simple direct factor itself gives the inner automorphisms. The associated projective module of $T$ is faithful and absolutely simple by [projective_section](1_slots.md#6_vectors/1_slots::lem::projective_section) and [simple_slots](1_slots.md#6_vectors/1_slots::prop::simple_slots). In particular its lifts span the entire matrix algebra. The projective action of the stabilizer on the slot factors through $J$. The product of the slot dimensions is at most $m$.

---

<a id="6_vectors/3_coordinates::lem::labels"></a>`lem::labels` << [def::leaf](#6_vectors/3_coordinates::def::leaf)

**Lemma (A separating family of coordinates).**
There is a constructible injection
$$
              V^{\otimes4}\ \longrightarrow\
                   \bigoplus_{\alpha\in\mathcal A}W_\alpha
$$
on the working extension field, with surjective coordinate maps $\pi_\alpha$. The group $H$ permutes the labels and transports their kernels. There are at most $m^{132}$ labels, total dimension at most $m^{136}$ and at most $m^{264}$ ordered label pairs. The maps between coordinates induced by $\rho(g)^{\otimes4}$ are computable genuine linear maps and compose exactly.

**Proof.**

1. **Coordinate maps.** Use [tensor_factors](1_slots.md#6_vectors/1_slots::lem::tensor_factors) and group the four copies of each factor together. Every abelian chief factor contributes a basis of permuted lines on its fourth power by [isotropic_plane](1_slots.md#6_vectors/1_slots::lem::isotropic_plane), all over the common field. Use the projections onto this direct sum. The total number of abelian line labels is at most $m^4$.

   For a compressed slot identify $T$ naturally by [basic](../1_groups/3_services.md#1_groups/3_services::lem::basic). Then $A_j\le J\le S_j$. In each of the four copies use the same quotient maps from [quotients](2_alternating.md#6_vectors/2_alternating::cor::quotients), transported by the fixed identifications between slots. Hence the slot label is an ordered quadruple $(B_1,B_2,B_3,B_4)$ of $u$-subsets. The remaining slots have a single label with the identity projection.

2. **Tensoring the injections.** Tensoring these injections and distributing over the direct sums gives the claimed map. Every coordinate is surjective by tensoring surjective maps over a field. By [short](2_alternating.md#6_vectors/2_alternating::prop::short) the four labels at a compressed slot contribute at most $h^{128}$ choices. Multiplying and using $\prod h\le m$ gives $m^{132}$. Each $W_\alpha$ has dimension at most $m^4$ by surjectivity. This gives all the stated counts.

   For the injection, choose a linear left inverse for each combined map into its direct sum. Their tensor product is a left inverse for the tensor of the combined maps. Distributing the tensor across sums is then just a change of coordinates. The separate counts are $m^4$ from the abelian lines and $\prod h^{128}\le m^{128}$ from the compressed slots. Hence there are at most $m^{132}$ labels. Multiplying by $m^4$ gives the total dimension, and squaring the label count gives the pair count.

   The action on each component transports its kernel under the specified label change. For tensor products of surjections the kernel is the sum of the spaces with one factor in the corresponding kernel, as seen in adapted bases. Thus the full action transports $\ker\pi_\alpha$ to $\ker\pi_{\alpha^g}$. Let $D_{\alpha,g}$ denote the induced map. It is characterized by

   $$
                \pi_\alpha D_{\alpha,g}
                     =\rho(g)^{\otimes4}\pi_{\alpha^g}.
   $$

   To compute it apply any linear section of $\pi_\alpha$, then the genuine map $\rho(g)^{\otimes4}$, then $\pi_{\alpha^g}$. The result is independent of the section by the kernel condition. Applying the displayed identity twice gives $D_{\alpha,g}D_{\alpha^g,h}=D_{\alpha,gh}$ since $\pi_\alpha$ is surjective. This construction retains the scalar which could be lost by multiplying arbitrary projective slot lifts. $\blacksquare$

---

## Extending to a full product

<a id="6_vectors/3_coordinates::def::atoms"></a>`def::atoms` << [def::leaf](#6_vectors/3_coordinates::def::leaf)

**Definition (Formal groups at one label).**
Fix one coordinate label $\alpha$. In a compressed slot put
$$
                     R=B_1\cup B_2\cup B_3\cup B_4,\qquad w=|R|.
$$
The membership patterns in the four ordered subsets partition $R$ into at most fifteen nonempty atoms. The complement of $R$ is an additional possible atom. From the stabilizer in $J$ of the ordered quadruple take the image on $R$ together with the sign on its complement, omitting that sign for a complement of size at most one. Call this the formal group of the slot. On an uncompressed slot use $J$ itself.

Group slots by their original chief layer and, when compressed, by the $J$-orbit of the ordered quadruple. In each type allow all the formal groups independently and all permutations of those slots. Denote by $P_\alpha$ the product of the resulting wreath products. For its faithful permutation representation use $R$ and at most two sign points in a compressed slot, the regular domain of $J$ otherwise, and a single dummy point whenever the domain would be empty.

---

<a id="6_vectors/3_coordinates::lem::formal"></a>`lem::formal` << [def::atoms](#6_vectors/3_coordinates::def::atoms), [4_positions/3_batches::def::projective](../4_positions/3_batches.md#4_positions/3_batches::def::projective)

**Lemma (Projective ambient action).**
The actual stabilizer $H_\alpha$ has a computable homomorphism into $P_\alpha$, and its projective action on $W_\alpha$ factors through the restriction of a computable projective action of $P_\alpha$. Within a compressed slot its formal group contains the alternating groups on all atoms in $R$ independently and has order at most $2w!$. Lifts on disjoint sets of slots commute.

**Proof.**

1. **Stabilizer.** The stabilizer of the ordered quadruple in $J$ permutes the letters of each atom. Its kernel on the formal data is the alternating group on the complement. That subgroup is contained in the complementary alternating group for each $B_i$, so it acts projectively trivially on all four quotients by [quotients](2_alternating.md#6_vectors/2_alternating::cor::quotients). Thus the projective maps descend. The formal group includes the independent even permutations within all atoms of $R$ and has at most $w!$ permutations there and at most two sign values.

   A letter of $R$ has a nonzero membership vector in $\{0,1\}^4$, so there are at most $2^4-1$ atoms inside $R$. An even permutation supported on one atom stabilizes all four subsets and belongs to $J$ also when $J=A_j$. Such permutations on different atoms have disjoint supports. Fixing $R$ pointwise and requiring an even permutation on the complement leaves precisely the alternating group there, including the trivial group for a complement of size zero, one or two.

2. **Identifications.** Identify copies of $T$ by [basic](../1_groups/3_services.md#1_groups/3_services::lem::basic). In a compressed slot use the generators of $J$ to search on the ordered quadruples. There are at most $h^{128}$ by [labels](#6_vectors/3_coordinates::lem::labels). Save a transporter from each quadruple to its orbit representative and generators for its stabilizer. The induced identifications on all four quotient spaces are valid projectively. This includes the parity restriction when $J=A_j$.

   With these choices, every transition between slots in a type is induced by a stabilizer of the representative quadruple, since the fixed identifications can first be undone and then reapplied. The permutations on the $R$ sets and the signs compose by the ordinary group law. On uncompressed positions the transition homomorphism follows directly from [simple_slots](1_slots.md#6_vectors/1_slots::prop::simple_slots).

3. **Tensor product action.** On each type use the tensor product of the local projective maps together with the ordinary tensor permutations. Changing any lift changes the whole tensor map by a scalar. Commuting disjoint lifts can be chosen to act on disjoint tensor factors, so all lifts there commute. The abelian line part contributes only an overall scalar for a stabilizer. This realizes the desired projective extension. All identifications and maps are computable from the preceding constructions using generator images and the linear sections of [labels](#6_vectors/3_coordinates::lem::labels). $\blacksquare$

---

## Separating the small local groups

<a id="6_vectors/3_coordinates::prop::reduce"></a>`prop::reduce` << [def::atoms](#6_vectors/3_coordinates::def::atoms), [4_positions/3_batches::def::mixed](../4_positions/3_batches.md#4_positions/3_batches::def::mixed), [1_groups/3_services::def::sizes](../1_groups/3_services.md#1_groups/3_services::def::sizes)

**Proposition (Reduction of a coordinate stabilizer).**
Suppose $\log m\le d^5$. The image $A_\alpha$ of $H_\alpha$ in $P_\alpha$ has a computable subgroup $A_\alpha^0$ of index at most $m^{838}$ with mixed action satisfying
$$
          D\le129\log m\le d^{10},\qquad
          \ell_v\le 10^5\log^2(d+2).
$$
Its position group lies in $\Gamma_d$. The construction takes $P^{O(1)}N^{O(1)}$ bit operations. It includes the case of no positions.

**Proof.**

1. **Restricting the large slots.** Call a compressed slot large if $w>\log(d+2)$. This comparison uses $2^w>d+2$. All other slots are small. By [short](2_alternating.md#6_vectors/2_alternating::prop::short),

   $$
                  w\le4u\le128\log h,\qquad
                  \sum w\le128\log m .
   $$

   The number $l$ of large slots is at most $128\log m/\log(d+2)$ and also at most $\log m\le d^5$. Take the kernel on these slots. Its index is at most $l!\le m^{768}$, since $\log l\le6\log(d+2)$ for $l>0$.

   For $l>0$ use $\log(l!)\le l\log l\le (128\log m/\log(d+2))\,6\log(d+2)=768\log m$. For $l=0$ there is no permutation cost. At most $\log m$ slots occur in all, because each has dimension at least two.

   At each fixed large slot restrict its formal group to the product of the alternating groups on the atoms in $R$ of size at least five, acting trivially elsewhere. This normal subgroup is available by [formal](#6_vectors/3_coordinates::lem::formal). Its index is at most $2(4!)^{15}<2^{70}$, allowing the sign on the complement, parity in retained atoms and all permutations of the other atoms. Intersect the kernels of the maps to these individual quotients on the actual group. The resulting index from this step is at most $2^{70l}\le m^{70}$. Obtain the kernels and enumerate their cosets by [maps](../1_groups/1_presentations.md#1_groups/1_presentations::lem::maps) and generator orbits. Correlations with small slots are retained.

   At a retained atom the quotient by its alternating group has order at most two. At a discarded atom of size at most four we may pay the full factorial, at most $4!$. Consequently the same bound $4!$ covers either kind of atom. With one possible sign outside $R$ this gives the stated factor $2(4!)^{15}$. Imposing all the quotient kernels costs at most the product of these bounds even if the images are correlated. Together the two indices are at most $m^{768+70}=m^{838}$.

2. **Local orders.** Use the letters in each retained atom as one alternating set. Use each small slot as one local position with its formal group $L_v$. For an uncompressed slot, [letters](../1_groups/3_services.md#1_groups/3_services::lem::letters) and two-generation<sup>[GK](../references.md#references::ref::GK)</sup> give $\ell_v\le2\log|T|\le1024\log^2(d+2)$. In a compressed small slot $\ell_v\le1+\log(w!)$ with $w\le\log(d+2)$. This proves the local bound, including $w=0$. Enumerate just these small groups by generator search. For a retained atom use generators given by three-cycles, lifted to the ordered-quadruple stabilizer.

3. **Action.** There are at most $\log m$ small slots and $128\log m$ retained letters in total. The independent retained alternating groups and the small-slot wreath products realize the restricted formal data faithfully, since we imposed the trivial maps on the discarded parts. Use regular local domains for the small slots. The coordinate action extends projectively to the entire ambient group by [formal](#6_vectors/3_coordinates::lem::formal).

   Thus $D\le129\log m$. In this regime $129\log m\le129d^5\le d^{10}$ because $d\ge5$. The inequalities also give $D=0$ when $m=1$.

   The position group is an image of a subgroup of the actual $H_\alpha$ and lies in $\Gamma_d$ by [section](../1_groups/1_presentations.md#1_groups/1_presentations::lem::section). The kernels on large slots use only their permutation on slots and the bounded quotients on the atoms. Each bounded quotient is given by signs and by permutations of at most four letters per small atom. Thus the data are computable in $P^{O(1)}N^{O(1)}$ time by [basic](../1_groups/3_services.md#1_groups/3_services::lem::basic) and the orbit searches, with no external requests. $\blacksquare$

---

<a id="6_vectors/3_coordinates::lem::coordinate"></a>`lem::coordinate` << [def::leaf](#6_vectors/3_coordinates::def::leaf), [def::atoms](#6_vectors/3_coordinates::def::atoms), [1_groups/3_services::def::sizes](../1_groups/3_services.md#1_groups/3_services::def::sizes), [4_positions/3_batches::def::mixed](../4_positions/3_batches.md#4_positions/3_batches::def::mixed)

**Lemma (Exact coordinate entries).**
Fix two fourth-power vectors and their families of coordinates as in [labels](#6_vectors/3_coordinates::lem::labels). For every ordered pair of labels one can compute all group elements carrying the first label to the second and the first coordinate vector exactly to the second. This uses at most $m^{838}$ mixed line transports per pair and polynomial work in $PN$ for $\log m\le d^5$. If $\log m>d^5$ it uses one such transport on local positions and polynomial additional work in $N$. Neither reduction makes external intersection requests.

**Proof.**

1. **Label transport.** Use an actual transporter of the labels, if it exists, to move the target back by the inverse genuine coordinate map. In the source stabilizer both vectors now belong to the same $W_\alpha$. Two zero vectors impose no constraint and just one zero precludes a solution. For nonzero vectors first solve the line condition.

2. **Line transport.** Apply [formal](#6_vectors/3_coordinates::lem::formal). For $\log m\le d^5$ take the cosets of [reduce](#6_vectors/3_coordinates::prop::reduce) in the actual image $A_\alpha$. For $\log m>d^5$ there are no compressed slots. Use the whole actual image as a single branch. In this range even enumerating the individual groups of order at most $2^{2\eta}$ takes polynomial time in $m$ since $\eta=O(d\log d)$.

   In each branch move the target line back by its representative and request mixed transport with the scalar algebra. Restore the representatives and combine by [cosets](../1_groups/1_presentations.md#1_groups/1_presentations::lem::cosets), since the union is a line transporter. It is contained in the actual image, so pull it back without intersection to $H_\alpha$.

3. **Scalar correction.** Write $x$ for the nonzero source coordinate and $y$ for the target coordinate already pulled back by a label transporter $t$. Let the line answer in $H_\alpha$ be $Lr$, with $L$ stabilizing the source line. Compute $\delta$ by $yD_{\alpha,r}^{-1}=\delta x$. On $L$ define $\chi$ by $xD_{\alpha,k}=\chi(k)x$. This is a homomorphism by the genuine composition law. For $k\in L$ one has

   $$
       xD_{\alpha,kr}=y
       \quad\Longleftrightarrow\quad
       xD_{\alpha,k}=yD_{\alpha,r}^{-1}
       \quad\Longleftrightarrow\quad
       \chi(k)=\delta .
   $$

   Use [scalar_preimage](../2_algebra/2_solvable.md#2_algebra/2_solvable::lem::scalar_preimage) on the permutation cover of $L$ to compute the entire fiber. The original denominator acts trivially. Multiply the answer by $r$ and then by $t$. This last step is the reason for computing $D_{\alpha,g}$ from the original linear action even when the larger formal action is available projectively. All lifts and preimages are through homomorphisms onto their specified images. $\blacksquare$
