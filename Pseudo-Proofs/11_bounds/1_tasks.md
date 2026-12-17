---
namespace: 11_bounds/1_tasks
imports:
  - ../2_groups/1_presentations.md
  - ../2_groups/3_services.md
  - ../2_groups/4_mass.md
  - ../2_groups/5_compact.md
  - ../8_height/3_closure.md
  - ../9_structure/1_matching.md
  - ../9_structure/2_layers.md
  - ../9_structure/3_alignment.md
  - ../9_structure/4_common.md
  - ../10_abelian/1_equations.md
  - ../10_abelian/2_homogeneous.md
  - ../10_abelian/3_preliminary.md
---

# Depth, masses and concrete covers

The potential controls how many times the recursion can pass through an intersection. A homogeneous vector split can branch between two such visits. We give those splits a separate weight so that the same summation covers all paths. We then realize the resulting tasks on explicit permutation domains.

## The structural recursion

<a id="11_bounds/1_tasks::def::scale"></a>`def::scale` << [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes), [9_structure/1_matching::def::ordinary](../9_structure/1_matching.md#9_structure/1_matching::def::ordinary), [9_structure/1_matching::def::available](../9_structure/1_matching.md#9_structure/1_matching::def::available), [10_abelian/1_equations::def::preliminary](../10_abelian/1_equations.md#10_abelian/1_equations::def::preliminary), [10_abelian/2_homogeneous::def::vector](../10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::def::vector), [9_structure/2_layers::def::schedule](../9_structure/2_layers.md#9_structure/2_layers::def::schedule), [9_structure/2_layers::def::potential](../9_structure/2_layers.md#9_structure/2_layers::def::potential)

**Definition (Initial scale and task tree).**
Start with one ordinary task C. Let $b_0\ge16$ bound $d$ and the sum of the initial top and local cover degrees. Its kernel is $\prod_i P_i$ and its original top is $Q$. Use $X=16+b_0$ and $\eta=\eta_d$. Take a compressed input of measure $b_0\le N\le b_0^{O(1)}$ in [sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes). Such an input consists of generator arrays, partitions, representatives, denominators and generator images on the initial domains. Extra lifts for recovering an answer on a preceding presentation stay with the caller.

The estimate $X$ controls the number of tasks. It stays fixed even if constructing one task uses lists with $(\mathfrak q_d b_0)^{O(1)}$ entries. Those lists will be used for local group calculations.

Each C node performs the entire two-stage schedule<sup>[schedule](../9_structure/2_layers.md#9_structure/2_layers::def::schedule)</sup>. Its actual recursive children are the final upper groups, projected intersections and tasks from abelian equations. The other nodes are preliminary intersections R and homogeneous vector tasks V. Use the masses and potentials in [potential](../9_structure/2_layers.md#9_structure/2_layers::def::potential), [preliminary](../10_abelian/1_equations.md#10_abelian/1_equations::def::preliminary) and [vector](../10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::def::vector). A trivial top-kernel C or R is handled by the top as local work. A terminal V needs no recursive children.

The three letters refer to different questions. In C the input is a coset intersection with a product kernel. In R we have independent kernel copies from a vector equation and must impose the original relations between them. In V the kernel acts by copies of a single simple module. Task mass, which bounds the sizes of the children, is distinct from the potential, which bounds the number of successive changes of type C or R.

---

<a id="11_bounds/1_tasks::lem::path"></a>`lem::path` << [def::scale](#11_bounds/1_tasks::def::scale), [9_structure/1_matching::def::local](../9_structure/1_matching.md#9_structure/1_matching::def::local), [9_structure/2_layers::def::potential](../9_structure/2_layers.md#9_structure/2_layers::def::potential)

**Lemma (Sections, position limit and depth).**
Every individual child kernel factor is a section of an individual parent factor. Every local test has at most $M_0$ positions, and all required group parameters are at most $\eta$. A path has at most $2^{63}\log X$ nodes of kinds C and R, including terminal ones. Every sequence of V-only edges is finite.

**Proof.**

1. **Local orders.** The upper groups use local quotients by [layer](../9_structure/2_layers.md#9_structure/2_layers::prop::layer). The projected child bounds are [first](../9_structure/2_layers.md#9_structure/2_layers::prop::first) and [second](../9_structure/4_common.md#9_structure/4_common::thm::second). The abelian child sections follow from [faithful](../10_abelian/1_equations.md#10_abelian/1_equations::lem::faithful) and [support](../10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::lem::support). For tasks V and R use [split](../10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::prop::split), [direct](../10_abelian/3_preliminary.md#10_abelian/3_preliminary::lem::direct) and [aggregate](../10_abelian/3_preliminary.md#10_abelian/3_preliminary::lem::aggregate). Thus every individual log order is at most the initial $M_0$. Section, extension and product closure of the group parameter<sup>[parameters](../2_groups/1_presentations.md#2_groups/1_presentations::def::parameters)</sup> controls also the top extensions and the auxiliary products.

2. **Positions.** The position limit on the projected rows is [rows](../9_structure/2_layers.md#9_structure/2_layers::lem::rows). Restrictions to distinguished suborbits only decrease the count. The nonprincipal case uses the slot estimate of [faithful](../10_abelian/1_equations.md#10_abelian/1_equations::lem::faithful). At a direct preliminary task use the log order of any local copy. At an aggregate task use the bound $br\le u\le M_0$ of [aggregate](../10_abelian/3_preliminary.md#10_abelian/3_preliminary::lem::aggregate). This last action may involve many coordinates, but is an image of the current ambient group and satisfies the parameter bound.

3. **Potential and depth.** By [height](../8_height/3_closure.md#8_height/3_closure::thm::height) and [size](../2_groups/4_mass.md#2_groups/4_mass::lem::size), the initial potential is at most $2^{46}\log X$, since the cover degree is at most $X$ and the mass is at most $X^2$. Potential never increases. Each C edge to a nontrivial child loses at least $\Delta_0=2^{-15}$ by the projected estimates above and the height drop for the quotients $P_i/F_i$, including the abelian children supported on them. An exceptional R loses at least one, and an ordinary conversion R goes directly to C by [charges](../10_abelian/3_preliminary.md#10_abelian/3_preliminary::cor::charges).

   Both terms of the potential are nonnegative on nontrivial groups. The initial upper bound divided by $\Delta_0$ is $2^{61}\log X$. Count the C and R nodes on a path and ignore intervening V nodes for the moment. Whenever a C node has a nonterminal successor, its outgoing edge spends at least $\Delta_0$. An exceptional R spends at least one. An ordinary conversion R has successor C, so two conversions cannot occur without an intervening C step. Allowing an initial and a final node gives at most $2(2^{61}\log X+1)+2\le2^{63}\log X$ counted nodes.

   One can also order the calls explicitly. For an active node of potential $\Phi$ use the lexicographic triple
   $$
       \bigl(\lceil\Phi/\Delta_0\rceil,\ \kappa,\ u_0\bigr),\qquad
       \kappa({\rm C})=0,\quad \kappa({\rm R})=1,\quad \kappa({\rm V})=2 ,
   $$
   with $u_0=u$ at V and zero elsewhere. Calls with trivial kernel are terminal and can be put below these triples. A C step and an exceptional R step decrease the first coordinate. An ordinary conversion and a V-to-R step decrease the second if the first is unchanged. On V edges no potential increase is possible by the section property. Each V-to-V transition divides the positive integer $u$ by at least two by [split](../10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::prop::split), so a V-only path is finite. $\blacksquare$

---

<a id="11_bounds/1_tasks::lem::transitions"></a>`lem::transitions` << [def::scale](#11_bounds/1_tasks::def::scale)

**Lemma (One level of the task tree).**
At a C or R node of mass $m$ the ordinary children have total mass at most $2048m$. The elementary layers processed at this node have total dimension times $\log p$ at most $2048m$, each layer counted in its own characteristic. Write $v$ for the charge of a simple equation. The sum of the $v$ is bounded by the latter total. Each equation gives at most one R child of mass at most $v$ and, for some integer $z\ge1$, at most $z^2$ V children of mass at most $v/z$.

At a V node of mass $m$ with children, there is an integer $b\ge2$. There are at most $b^2$ V children of mass $m/b$ and at most one R child of mass at most $m$.

**Proof.**

For C the two sums are at most $57m$ and $4m$ by [children](../9_structure/4_common.md#9_structure/4_common::lem::children). For R they are at most $1024m$ and $512m$ by [charges](../10_abelian/3_preliminary.md#10_abelian/3_preliminary::cor::charges). For each abelian product the layer charges sum to its log order, and [equation](../10_abelian/1_equations.md#10_abelian/1_equations::prop::equation) bounds the sum over its simple equations. Local solutions create no children. In [nonprincipal](../10_abelian/1_equations.md#10_abelian/1_equations::prop::nonprincipal) there is only the possible R child, so take $z=1$. In [principal](../10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::prop::principal) use the number of isotypic components as $z$. The V assertions are exactly the two kinds of children in [split](../10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::prop::split). $\blacksquare$

---

<a id="11_bounds/1_tasks::lem::count"></a>`lem::count` << [def::scale](#11_bounds/1_tasks::def::scale)

**Lemma (Fourth-power count).**
The number of tasks, every mass and the sum of the fourth powers of positive masses are bounded by $X^{2^{70}}$.

**Proof.**

Count each recursive occurrence separately. Calls on trivial C or R kernels are local top queries of their parent. If the root itself has trivial kernel there is just one task. For every other root run the following estimate on the positive masses. Give a node $t$ of mass $m$ weight
$$
 w(t)=
 \begin{cases}
 m^4 & \text{at C or R},\\
 4m^4 & \text{at V}.
 \end{cases}
$$
By [transitions](#11_bounds/1_tasks::lem::transitions), a simple equation of charge $v$ creates child weight at most $v^4+4z^2(v/z)^4\le5v^4$. Since $\sum x_i^4\le(\sum x_i)^4$ for nonnegative $x_i$, the children of a C or R node have combined weight at most
$$
              (2048m)^4+5(2048m)^4 \le 2^{47}w(t).
$$
At a V node the combined weight is at most
$$
                  4b^2(m/b)^4+m^4\le2m^4=w(t)/2 .
$$
The factor $4$ pays for the attached R child even if its mass equals the entire parent mass.

Let $k(t)$ count the **strict** ancestors of $t$ of kind C or R. Put $\widetilde w(t)=2^{-48 k(t)}w(t)$. On every edge out of C or R the extra discount is $2^{-48}$, and on every edge out of V it is one. In both cases the children have total discounted weight at most half that of their parent. Summation over depths gives
$$
 \sum_t m(t)^4
 \le \sum_t w(t)
 \le 2^{48\cdot 2^{63}\log X}\sum_t\widetilde w(t)
 \le 2^{48\cdot 2^{63}\log X}\,2X^8 .
$$
Here [path](#11_bounds/1_tasks::lem::path) bounds $k(t)$, and the initial mass is at most $X^2$ since the kernel order is at most the factorial of the cover degree. The tree is finite by the decreasing rank and finite branching. Since $9+48\cdot 2^{63}<2^{70}$ and every positive task mass is at least one, the same bound controls the count and every individual mass. $\blacksquare$

---

## Permutation covers

<a id="11_bounds/1_tasks::lem::covers"></a>`lem::covers` << [def::scale](#11_bounds/1_tasks::def::scale), [2_groups/1_presentations::def::presentation](../2_groups/1_presentations.md#2_groups/1_presentations::def::presentation), [9_structure/1_matching::def::ordinary](../9_structure/1_matching.md#9_structure/1_matching::def::ordinary), [10_abelian/2_homogeneous::def::vector](../10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::def::vector), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes)

**Lemma (Concrete covers and local copies).**
All child presentations, top maps and independent copies can be constructed as permutation quotients preserving the pointwise condition. For the reset actions use the faithful domains of [compact](../2_groups/5_compact.md#2_groups/5_compact::def::compact).

**Proof.**

1. **Quotients and pairs.** Keep the top cover on $\Delta$ and the local parts $\Delta_i$ of [ordinary](../9_structure/1_matching.md#9_structure/1_matching::def::ordinary). Adjoin the top denominator on $\Delta$ independently, fixing all other points and mapping to the identity. It is normalized by the cover. Its intersection with the cover already lies in the denominator, by the pointwise condition on every local part. This proves the extended map is well defined.

   A quotient by a local normal product only increases the denominator. To form a paired upper quotient take two local copies and synchronize their top permutations by the independent top denominator. The group of pairs with equal top is generated by lifts of top generators and the two separate top kernels. The pointwise condition holds on each copy. Parts representing trivial factors can be discarded by taking the images of the cover and denominator. Indeed a lift in the kernel of the restriction has trivial top and fixes every retained part pointwise, so its group image is trivial.

   For the synchronization in the paired construction, if the two covers give permutations $t_1,t_2$ on $\Delta$ with the same top element, then $t_1t_2^{-1}$ is in the top denominator. Prepend this element on $\Delta$ alone to the second lift. Now the two top permutations are the same. One copy of the top domain and two copies of each local part realize the desired pair without requiring equal local permutations.

2. **Resets.** For nonabelian projections use disjoint copies of $Y(T)$ on the simple factors, retaining the top cover. Choose identifications within each simple type once and use the actual conjugation maps between the copies by [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic). Each automorphism acts faithfully there by [small_action](../2_groups/5_compact.md#2_groups/5_compact::lem::small_action), so the pointwise condition holds. The top and conjugation determine the projected image. Adjoin independent local maps on their respective domains.

   In [first](../9_structure/2_layers.md#9_structure/2_layers::prop::first) combine a selected class into one part. Fixing it fixes its representative coordinate. In [expand](../9_structure/3_alignment.md#9_structure/3_alignment::prop::expand) and [second](../9_structure/4_common.md#9_structure/4_common::thm::second) use the natural letters, grouping the orbits or rows specified there.

   In [nonprincipal](../10_abelian/1_equations.md#10_abelian/1_equations::prop::nonprincipal) take the top and the actual conjugation maps on the simple factors of each orbit. If $g,h$ agree on these data, $gh^{-1}$ has trivial top and centralizes the simple product at each source orbit. Its affine action there is trivial by [faithful](../10_abelian/1_equations.md#10_abelian/1_equations::lem::faithful). Thus the permutation data determine the joint image, even though the matrices for the vector calculation are stored separately. Use the respective domains also for the independent copies.

3. **Copies at a principal equation.** Use the full old preimages of $D$ and $\Gamma$ in [types](../10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::def::types). For an R child use disjoint copies with labels

   $$
                      \Delta'_\alpha=\coprod_{i\in B_\alpha}\Delta_i^{(\alpha)} .
   $$

   The preimage of $D$ acts by its old top and transports copies using the old local maps from $(\alpha,i)$ to $(\alpha^q,i^q)$. This is well defined on labels by [support](../10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::lem::support). The desired image is the joint top and linear action. Also use the preimage of $\Gamma$ independently on the parts belonging to each single $\alpha$, with identity elsewhere. Its desired image is the independent action of $K_\alpha$.

   The simultaneous action normalizes the independent product and transports the copies compatibly with their intended images. Write a word as independent maps $k_\alpha$ followed by a simultaneous map $g$. With trivial top, $g$ lies over $\Gamma$. If $\Delta'_\alpha$ is fixed pointwise, the old lift $k_\alpha g$ fixes every supporting part $\Delta_i$ pointwise. Its projections to the corresponding $P_i$ are trivial by the old condition, so its action on $V_\alpha$ is trivial by [support](../10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::lem::support).

   This proves the new pointwise condition. Applied to the identity permutation on all parts it proves that the proposed homomorphism onto $\mathcal E$ is well defined. Use the joint kernel on the top and the linear maps as denominator. For a direct V child use just the preimage of $D_\alpha$ on $\Delta$ and the union of all parts supporting $\alpha$. This union is invariant. The same proof with no independent maps gives a single local part and the required joint image.

4. **Homogeneous edges.** On a V to V edge keep the old cover restricted to the preimage of $L_j$ and take the new joint top and summand map of [split](../10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::prop::split). For the attached R child add the $b$ block points to the top. The old top and the block action together have kernel $K'$. Take one copy of the old local part at each block, transport the copies under the original action and add the preimage of $K'$ on each copy independently.

   The same word argument applies. At trivial new top the simultaneous element lies over $K'$. If the $j$-th copy is fixed pointwise, the product on that copy is trivial by the parent condition and therefore acts trivially on $V_j$.

   At the preliminary quotient steps of [direct](../10_abelian/3_preliminary.md#10_abelian/3_preliminary::lem::direct) and [aggregate](../10_abelian/3_preliminary.md#10_abelian/3_preliminary::lem::aggregate) use larger denominators, duplicating local parts for the paired quotient when needed. Retain the old preimages for the center equations.

   In particular the independent copies come from the kernel of the **joint** top map. The action of a block stabilizer is used for a V child only. It may be larger than the image of $K'$ used for R.

5. **Lifts and denominators.** Use [maps](../2_groups/1_presentations.md#2_groups/1_presentations::lem::maps) and [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic) on the stated images. In particular a joint top and linear kernel can be computed by restricting to the top kernel first. For an affine action take the homogeneous matrices with a final coordinate. Compress the generators on every new domain. The independent generators in the constructions require one copy of a supplied generating set per coordinate. No enumeration of their product is used. $\blacksquare$
