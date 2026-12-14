---
namespace: 10_bounds/1_tasks
imports:
  - ../1_groups/1_presentations.md
  - ../1_groups/3_services.md
  - ../1_groups/4_mass.md
  - ../7_height/3_closure.md
  - ../8_structure/1_matching.md
  - ../8_structure/2_layers.md
  - ../8_structure/3_alignment.md
  - ../8_structure/4_common.md
  - ../9_abelian/1_equations.md
  - ../9_abelian/2_homogeneous.md
  - ../9_abelian/3_preliminary.md
---

# Depth, masses and concrete covers

Three estimates are needed. The height and mass control how many times we descend. Fourth powers control the branching at homogeneous splits. Finally, the product of mass and largest local domain controls the size of all copied permutation covers.

## The structural recursion

<a id="10_bounds/1_tasks::def::scale"></a>`def::scale` << [1_groups/3_services::def::sizes](../1_groups/3_services.md#1_groups/3_services::def::sizes), [8_structure/1_matching::def::ordinary](../8_structure/1_matching.md#8_structure/1_matching::def::ordinary), [8_structure/1_matching::def::available](../8_structure/1_matching.md#8_structure/1_matching::def::available), [9_abelian/1_equations::def::preliminary](../9_abelian/1_equations.md#9_abelian/1_equations::def::preliminary), [9_abelian/2_homogeneous::def::vector](../9_abelian/2_homogeneous.md#9_abelian/2_homogeneous::def::vector), [8_structure/2_layers::def::schedule](../8_structure/2_layers.md#8_structure/2_layers::def::schedule), [8_structure/2_layers::def::potential](../8_structure/2_layers.md#8_structure/2_layers::def::potential)

**Definition (Initial scale and task tree).**
Start with one ordinary task C of input length $N$ as in [sizes](../1_groups/3_services.md#1_groups/3_services::def::sizes). Its kernel is $\prod_i P_i$ and its original top is $Q$. Use $X=16+N$ and $\eta=\eta_d$. The scale $P=2^{r^2}$ is distinct from the local groups $P_i$.

Each C node performs the entire two-stage schedule<sup>[schedule](../8_structure/2_layers.md#8_structure/2_layers::def::schedule)</sup>. Its actual recursive children are the final upper groups, projected intersections and tasks from abelian equations. The other nodes are preliminary intersections R and homogeneous vector tasks V. Use the masses and potentials in [potential](../8_structure/2_layers.md#8_structure/2_layers::def::potential), [preliminary](../9_abelian/1_equations.md#9_abelian/1_equations::def::preliminary) and [vector](../9_abelian/2_homogeneous.md#9_abelian/2_homogeneous::def::vector). A trivial top-kernel C or R is handled by the top as local work. A terminal V needs no recursive children.

The three letters refer to different questions. In C the input is a coset intersection with a product kernel. In R we have independent kernel copies from a vector equation and must impose the original relations between them. In V the kernel acts by copies of a single simple module. Task mass, which bounds the sizes of the children, is distinct from the potential, which bounds the number of successive changes of type C or R.

---

<a id="10_bounds/1_tasks::lem::path"></a>`lem::path` << [def::scale](#10_bounds/1_tasks::def::scale), [8_structure/1_matching::def::local](../8_structure/1_matching.md#8_structure/1_matching::def::local), [8_structure/2_layers::def::potential](../8_structure/2_layers.md#8_structure/2_layers::def::potential)

**Lemma (Sections, position limit and depth).**
Every individual child kernel factor is a section of an individual parent factor. Every local test has at most $M_0$ positions, and all required group parameters are at most $\eta$. A path has at most $2^{63}\log X$ nodes of kinds C and R, including terminal ones. Every sequence of V-only edges is finite.

**Proof.**

1. **Local orders.** The upper groups use local quotients by [layer](../8_structure/2_layers.md#8_structure/2_layers::prop::layer). The projected child bounds are [first](../8_structure/2_layers.md#8_structure/2_layers::prop::first) and [second](../8_structure/4_common.md#8_structure/4_common::thm::second). The abelian child sections follow from [faithful](../9_abelian/1_equations.md#9_abelian/1_equations::lem::faithful) and [support](../9_abelian/2_homogeneous.md#9_abelian/2_homogeneous::lem::support). For V and R use [split](../9_abelian/2_homogeneous.md#9_abelian/2_homogeneous::prop::split), [direct](../9_abelian/3_preliminary.md#9_abelian/3_preliminary::lem::direct) and [aggregate](../9_abelian/3_preliminary.md#9_abelian/3_preliminary::lem::aggregate). Thus every individual log order is at most the initial $M_0$. Section, extension and product closure of the group parameter<sup>[parameters](../1_groups/1_presentations.md#1_groups/1_presentations::def::parameters)</sup> controls also the top extensions and the auxiliary products.

2. **Positions.** The position limit on the projected rows is [rows](../8_structure/2_layers.md#8_structure/2_layers::lem::rows). Restrictions to distinguished suborbits only decrease the count. The nonprincipal case uses the slot estimate of [faithful](../9_abelian/1_equations.md#9_abelian/1_equations::lem::faithful). At a direct preliminary task use the log order of any local copy. At an aggregate task use the bound $br\le u\le M_0$ of [aggregate](../9_abelian/3_preliminary.md#9_abelian/3_preliminary::lem::aggregate). This last action may involve many coordinates, but is an image of the current ambient group and satisfies the parameter bound.

3. **Potential and depth.** By [height](../7_height/3_closure.md#7_height/3_closure::thm::height) and [size](../1_groups/4_mass.md#1_groups/4_mass::lem::size), the initial potential is at most $2^{46}\log X$, since the cover degree is at most $X$ and the mass is at most $X^2$. Potential never increases. Each C edge to a nontrivial child loses at least $\Delta_0=2^{-15}$ by the projected estimates above and the height drop for the quotients $P_i/F_i$, including the abelian children supported on them. An exceptional R loses at least one, and an ordinary conversion R goes directly to C by [charges](../9_abelian/3_preliminary.md#9_abelian/3_preliminary::cor::charges).

   Both terms of the potential are nonnegative on nontrivial groups. The initial upper bound divided by $\Delta_0$ is $2^{61}\log X$. Count the C and R nodes on a path and ignore intervening V nodes for the moment. Whenever a C node has a nonterminal successor, its outgoing edge spends at least $\Delta_0$. An exceptional R spends at least one. An ordinary conversion R has successor C, so two conversions cannot occur without an intervening C step. Allowing an initial and a final node gives at most $2(2^{61}\log X+1)+2\le2^{63}\log X$ counted nodes.

   On intervening V edges no potential increase is possible by the section property. Each V-to-V transition divides the positive integer $u$ by at least two by [split](../9_abelian/2_homogeneous.md#9_abelian/2_homogeneous::prop::split), so a V-only path is finite. $\blacksquare$

---

<a id="10_bounds/1_tasks::lem::count"></a>`lem::count` << [def::scale](#10_bounds/1_tasks::def::scale), [8_structure/2_layers::def::schedule](../8_structure/2_layers.md#8_structure/2_layers::def::schedule)

**Lemma (Fourth-power count).**
The number of tasks, every mass and the sum of the fourth powers of positive masses are bounded by $X^{2^{70}}$.

**Proof.**

Charge a positive task of mass $m$ by $m^4$. Count generations at C and R tasks. Include the intervening V trees in the charge leading to the next generation.

1. **Ordinary and preliminary calls.** Each C stage has an upper group and at most one paired upper group, giving multiplicity at most three. In two stages the final upper multiplicity is at most nine and the total input multiplicity for projected calls is at most $1+3=4$. There are at most three projected calls per instance, each of mass at most four times its input mass by [first](../8_structure/2_layers.md#8_structure/2_layers::prop::first) and [second](../8_structure/4_common.md#8_structure/4_common::thm::second). Thus the sum of ordinary child masses is at most $(9+4\cdot3\cdot4)m=57m$. The total log orders available for abelian charges are at most $4m$.

   The multiplicity three counts a first upper call with one copy and a paired upper call with two. A second such step gives $1+2+2+4=9$ copies summed over the final upper calls. The stage inputs that can also produce projected children have total multiplicity $1+(1+2)=4$. These estimates allow all calls even when an empty answer would already stop the algorithm.

   At an R node the corresponding two sums are at most $1024m$ and $512m$ by [charges](../9_abelian/3_preliminary.md#9_abelian/3_preliminary::cor::charges). Allow $2048m$ for each sum in both cases. These are bounds before taking fourth powers.

2. **Vector charges.** A simple affine equation of charge $v$ gives at most one R child of mass at most $v$ and at most $z^2$ vector children of mass at most $v/z$, by [nonprincipal](../9_abelian/1_equations.md#9_abelian/1_equations::prop::nonprincipal) and [principal](../9_abelian/2_homogeneous.md#9_abelian/2_homogeneous::prop::principal). Each kind therefore contributes at most $v^4$. The sum of the $v$ is bounded by the total abelian charge, by [equation](../9_abelian/1_equations.md#9_abelian/1_equations::prop::equation).

   A homogeneous split gives $b^2$ vector children of mass $m/b$ and at most one attached R of mass at most $m$. Its vector children have total charge at most $m^4/4$. Thus a V tree with initial mass $v$ has total vector charge at most $4v^4/3$. Its attached R nodes cost at most another $4v^4/3$.

   For the first level of a vector tree the calculation is $b^2(m/b)^4=m^4/b^2\le m^4/4$. Treat the attached R separately. It starts the next counted generation, so no children of that R are included in this geometric series. The same calculation for the vector roots at one affine equation gives $z^2(v/z)^4\le v^4$.

3. **Summing generations.** Use $\sum x_i^4\le(\sum x_i)^4$ for nonnegative $x_i$. For a C or R node of mass $m$, the ordinary children contribute at most $(2048m)^4$. For all its affine equations, the direct R children, the V trees and their attached R children contribute at most

   $$
       (1+4/3+4/3)\sum_v v^4
          \le (1+4/3+4/3)(2048m)^4 ,
   $$

   where the sum runs over occurrences of equations. Thus $8\cdot2048^4<2^{60}$ is a valid multiplier for one generation, including the intervening V nodes. The initial mass is at most $X^2$ because the direct product kernel embeds in the given group, whose order is at most the factorial of the cover degree. Its fourth power is at most $X^8$. There are at most $2^{63}\log X$ counted generations by [path](#10_bounds/1_tasks::lem::path). Summing the geometric upper bounds fits the claimed exponent since

   $$
                              8+60\cdot2^{63}+2<2^{70}.
   $$

   For example the sum of the bounds from the initial level through depth $g$ is at most $2X^8\,2^{60g}$. With $g\le2^{63}\log X$ this is below $X^{2^{70}}$ with room for the terminal convention. Tasks with positive charge have mass at least one, so this sum also bounds their count and each individual mass. A trivial-kernel upper call is a top query charged to the parent. Zero-mass terminals need no further task tree. $\blacksquare$

---

## Permutation covers

<a id="10_bounds/1_tasks::lem::covers"></a>`lem::covers` << [def::scale](#10_bounds/1_tasks::def::scale), [1_groups/1_presentations::def::presentation](../1_groups/1_presentations.md#1_groups/1_presentations::def::presentation), [8_structure/1_matching::def::ordinary](../8_structure/1_matching.md#8_structure/1_matching::def::ordinary), [9_abelian/2_homogeneous::def::vector](../9_abelian/2_homogeneous.md#9_abelian/2_homogeneous::def::vector), [1_groups/3_services::def::sizes](../1_groups/3_services.md#1_groups/3_services::def::sizes)

**Lemma (Concrete covers and local copies).**
All child presentations, top maps and independent copies can be constructed as permutation quotients preserving the pointwise condition. All the reset actions use the faithful domains of [sizes](../1_groups/3_services.md#1_groups/3_services::def::sizes).

**Proof.**

1. **Quotients and pairs.** Keep the top cover on $\Delta$ and the local parts $\Delta_i$ of [ordinary](../8_structure/1_matching.md#8_structure/1_matching::def::ordinary). Adjoin the top denominator on $\Delta$ independently, fixing all other points and mapping to the identity. It is normalized by the cover. Its intersection with the cover already lies in the denominator, by the pointwise condition on every local part. This proves the extended map is well defined.

   A quotient by a local normal product only increases the denominator. To form a paired upper quotient take two local copies and synchronize their top permutations by the independent top denominator. The group of pairs with equal top is generated by lifts of top generators and the two separate top kernels. The pointwise condition holds on each copy. Parts representing trivial factors can be discarded by taking the images of the cover and denominator. Indeed a lift in the kernel of the restriction has trivial top and fixes every retained part pointwise, so its group image is trivial.

   For the synchronization in the paired construction, if the two covers give permutations $t_1,t_2$ on $\Delta$ with the same top element, then $t_1t_2^{-1}$ is in the top denominator. Prepend this element on $\Delta$ alone to the second lift. Now the two top permutations are the same. One copy of the top domain and two copies of each local part realize the desired pair without requiring equal local permutations.

2. **Resets.** For nonabelian projections use disjoint copies of $\Delta(T)$ on the simple factors, retaining the top cover. Choose identifications within each simple type once and use the actual conjugation maps between the copies by [basic](../1_groups/3_services.md#1_groups/3_services::lem::basic). Each automorphism acts faithfully there, so the pointwise condition holds. The top and conjugation determine the projected image. Adjoin independent local maps on their respective domains. In [first](../8_structure/2_layers.md#8_structure/2_layers::prop::first) combine a selected class into one part. Fixing it fixes its representative coordinate. In [expand](../8_structure/3_alignment.md#8_structure/3_alignment::prop::expand) and [second](../8_structure/4_common.md#8_structure/4_common::thm::second) use the natural letters, grouping the orbits or rows specified there.

   In [nonprincipal](../9_abelian/1_equations.md#9_abelian/1_equations::prop::nonprincipal) the top and actual conjugation maps determine the affine action by [faithful](../9_abelian/1_equations.md#9_abelian/1_equations::lem::faithful). Indeed fix transporters between summands and align every other map with them. Its aligned action is that of a stabilizer, determined by the conjugation on the corresponding simple factors. Independent copies are imposed on the same separate domains. These are all resets to concrete actions.

   In this last reset suppose $g,h$ have the same top and the same factor transitions. Their difference $g h^{-1}$ has trivial top and centralizes the product of the simple groups in every source orbit. Its affine action on every orbit sum is trivial by [faithful](../9_abelian/1_equations.md#9_abelian/1_equations::lem::faithful). Thus forgetting the old affine matrices from the permutation domain loses no distinction in the joint image being represented. The matrices on generators are still available to the vector calculation.

3. **Copies at a principal equation.** Use the full old preimages of $D$ and $\Gamma$ in [types](../9_abelian/2_homogeneous.md#9_abelian/2_homogeneous::def::types). For an R child use disjoint copies with labels

   $$
                      \Delta'_\alpha=\coprod_{i\in B_\alpha}\Delta_i^{(\alpha)} .
   $$

   The preimage of $D$ acts by its old top and transports copies using the old local maps from $(\alpha,i)$ to $(\alpha^q,i^q)$. This is well defined on labels by [support](../9_abelian/2_homogeneous.md#9_abelian/2_homogeneous::lem::support). The desired image is the joint top and linear action. Also use the preimage of $\Gamma$ independently on the parts belonging to each single $\alpha$, with identity elsewhere. Its desired image is the independent action of $K_\alpha$.

   The simultaneous action normalizes this independent product and permutes its parts compatibly with the desired images. Write a word as independent maps followed by one simultaneous map. For a trivial top the last map comes from the preimage of $\Gamma$. If the word fixes $\Delta'_\alpha$ pointwise, on every supporting old part the product of the corresponding independent and simultaneous lifts is pointwise trivial. The old condition implies trivial coordinate there, hence trivial action on $V_\alpha$ by the support assertion.

   More explicitly let the simultaneous factor in the word be represented by $g$ and the independent factor at $\alpha$ by $k_\alpha$. When the top is trivial both have image in $\Gamma$. On the copy of each old part $i\in B_\alpha$ the permutation is the restriction of $k_\alpha g$. If the new part is fixed pointwise then each such restriction is the identity. The old pointwise condition kills the corresponding projections to $P_i$, and hence also to $P_i/F_i$. By [support](../9_abelian/2_homogeneous.md#9_abelian/2_homogeneous::lem::support) the action of this product on $V_\alpha$ is trivial. This checks the new kernel condition even when the old cover has a nontrivial denominator.

   This proves the new pointwise condition. Applied to the identity permutation on all parts it proves that the proposed homomorphism onto $\mathcal E$ is well defined. Use the joint kernel on the top and the linear maps as denominator. For a direct V child use just the preimage of $D_\alpha$ on $\Delta$ and the union of all parts supporting $\alpha$. This union is invariant. The same proof with no independent maps gives a single local part and the required joint image.

4. **Homogeneous edges.** On a V to V edge keep the old cover restricted to the preimage of $L_j$ and take the new joint top and summand map of [split](../9_abelian/2_homogeneous.md#9_abelian/2_homogeneous::prop::split). For the attached R child add the $b$ block points to the top. The old top and the block action together have kernel $K'$. Take one copy of the old local part at each block, transport the copies under the original action and add the preimage of $K'$ on each copy independently.

   The same word argument applies. At trivial new top the simultaneous element lies over $K'$. If the $j$-th copy is fixed pointwise, the product on that copy is trivial by the parent condition and therefore acts trivially on $V_j$.

   At the preliminary quotient steps of [direct](../9_abelian/3_preliminary.md#9_abelian/3_preliminary::lem::direct) and [aggregate](../9_abelian/3_preliminary.md#9_abelian/3_preliminary::lem::aggregate) use larger denominators, duplicating local parts for the paired quotient when needed. Retain the old preimages for the center equations.

   The old local part on a V-to-V step is used only for the subgroup fixing the chosen block. On a V-to-R step two lifts with the same new top agree on the old top and the block permutation, so their difference lies above $K'$. It preserves every block and the same pointwise argument applies independently at each copy. This is why it is the image of $K'$ on a block, potentially smaller than the image of its block stabilizer, that gives the new kernel coordinate.

5. **Lifts and denominators.** Use [maps](../1_groups/1_presentations.md#1_groups/1_presentations::lem::maps) and [basic](../1_groups/3_services.md#1_groups/3_services::lem::basic) on the stated images. In particular a joint top and linear kernel can be computed by restricting to the top kernel first. For an affine action take the homogeneous matrices with a final coordinate. Compress the generators on every new domain. The independent generators in the constructions require one copy of a supplied generating set per coordinate. No enumeration of their product is used. $\blacksquare$
