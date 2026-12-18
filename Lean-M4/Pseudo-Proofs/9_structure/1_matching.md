---
namespace: 9_structure/1_matching
imports:
  - ../2_groups/1_presentations.md
  - ../2_groups/2_sections.md
  - ../2_groups/3_services.md
  - ../2_groups/5_compact.md
  - ../4_tables/4_match.md
  - ../7_vectors/6_affine.md
---

# Local groups and propagation on linked rows

The structural algorithm keeps a projection to a group called the top. The local factors form the kernel of this projection. During a row comparison we store the top value and one root map. The remaining maps on a linked part are forced by these data.

## Tasks and relative requests

<a id="9_structure/1_matching::def::local"></a>`def::local` << [2_groups/5_compact::def::compact](../2_groups/5_compact.md#2_groups/5_compact::def::compact),  [2_groups/1_presentations::def::intersection](../2_groups/1_presentations.md#2_groups/1_presentations::def::intersection), [2_groups/1_presentations::def::parameters](../2_groups/1_presentations.md#2_groups/1_presentations::def::parameters), [2_groups/3_services::def::sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes)

**Definition (Local diagonal test).**
Use $\eta=\eta_d$ throughout the structural algorithm. For a nonabelian simple group $T$ embedding in $S_d$, a local group $B\in\widehat\Gamma_d$ on $m\ge1$ positions is transitive on its positions and satisfies
$$
        \operatorname{Inn}(T)^m\le B\le\operatorname{Aut}(T)\wr S_m.
$$
Use the faithful action on $m$ copies of $Y(T)$ from [compact](../2_groups/5_compact.md#2_groups/5_compact::def::compact). It has degree at most $3md\log d$ by [small_action](../2_groups/5_compact.md#2_groups/5_compact::lem::small_action). Give compressed generators for the actual $B$. Keep the local computations on $\Delta(T)$ of [sizes](../2_groups/3_services.md#2_groups/3_services::def::sizes) separate from this degree.

A local test intersects a given coset in $B^2$ with the diagonal. It is an intersection request. This includes intersection in $B$ by taking a product of two cosets, and the diagonal in the square of any section by [cosets](../2_groups/1_presentations.md#2_groups/1_presentations::lem::cosets).

---

<a id="9_structure/1_matching::def::ordinary"></a>`def::ordinary` << [2_groups/1_presentations::def::presentation](../2_groups/1_presentations.md#2_groups/1_presentations::def::presentation), [2_groups/1_presentations::def::intersection](../2_groups/1_presentations.md#2_groups/1_presentations::def::intersection), [def::local](#9_structure/1_matching::def::local)

**Definition (An ordinary task C).**
An ordinary task asks for internal coset intersection in $H$ with a specified surjection $\pi:H\to Q_H$ and a kernel given as a direct product
$$
                    S_H=\prod_{i\in I}P_i .
$$
The nontrivial factors are given as subgroups. Conjugation permutes them via the top $Q_H$. A cover of $H$ acts on
$$
                    \Delta\ \dot\cup\ \coprod_{i\in I}\Delta_i
$$
with restriction to $\Delta$ inducing the top through a specified quotient. It permutes the local parts according to the top. An element of the cover having trivial top and fixing $\Delta_i$ pointwise must have trivial image at coordinate $i$ of the kernel. We call this the pointwise condition. Discard trivial factors when convenient.

Think of the pointwise condition as a kernel inclusion. Restrict the full preimage of $S_H$ in the cover to the letters in $\Delta_i$. The kernel of this restriction lies in the kernel of the map to $P_i$. Thus the group induced on those letters has $P_i$ as a quotient. We shall sometimes keep those same letters after dividing $P_i$ by a normal subgroup. The condition still holds because a trivial coordinate remains trivial in the quotient.

At the initial task the top is $Q$ and $H\in\widehat\Gamma_d$. In particular $\eta(H)\le\eta$. Write
$$
                 M_0=\max\bigl(\{0\}\cup\{\log |P_i|:i\in I\}\bigr).
$$
It is the limit on the number of positions requested in a local test. A trivial kernel uses the top directly. An arbitrary group can be placed over a trivial top as a single factor with its entire cover as the local part.

---

<a id="9_structure/1_matching::def::available"></a>`def::available` << [def::local](#9_structure/1_matching::def::local), [def::ordinary](#9_structure/1_matching::def::ordinary), [2_groups/3_services::def::wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath)

**Definition (Available tops).**
A current top starts at $Q$ and can be restricted to subgroups or replaced by specified extensions in $\widehat\Gamma_d$. We use only the extensions described later in the structural algorithm. Besides a current top $J$, allow a product $J\times B$ with a bounded number of local groups, each on at most $M_0$ positions. Any factor may be trivial.

A relative calculation may request intersection on these products and their sections, and may issue short requests of [wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath) over them. Each request is for the entire answer coset or emptiness. We count all these requests separately. The algorithms implementing them will be proved after the structural bounds.

---

<a id="9_structure/1_matching::lem::primitive_kernel"></a>`lem::primitive_kernel` << [2_groups/1_presentations::def::parameters](../2_groups/1_presentations.md#2_groups/1_presentations::def::parameters)

**Lemma (A normal transitive subgroup).**
If $K\trianglelefteq L\le S_b$, $K$ is transitive, $L$ is primitive and $\eta(K)\le\eta$, then $\log |K|\le32\eta\log b$ for $b\ge2$.

**Proof.**

1. **Abelian case.** Choose a minimal normal subgroup $A$ of $L$ in $K$. It is transitive. For an elementary abelian $A$, the action is regular and the point stabilizer $L_x$ acts faithfully and irreducibly on it. An invariant subspace would give a block system of cosets. The normal subgroup $K_x$ of $L_x$ acts completely reducibly by translating any simple submodule of $K_x$ under $L_x$. Apply [primitive](../2_groups/2_sections.md#2_groups/2_sections::lem::primitive) and add $\log b$ for the orbit.

2. **Nonabelian case.** Otherwise $A=T^r$ with $r\le\log b$ by [transitive_product](../2_groups/2_sections.md#2_groups/2_sections::lem::transitive_product). Its centralizer has order at most $b$ by semiregularity. Charge at most $14\eta r$ for the permutation image of $K$ on the factors by [primitive](../2_groups/2_sections.md#2_groups/2_sections::lem::primitive) and $2\eta r$ for local automorphisms by [GK](../references.md#references::ref::GK). The bound follows. $\blacksquare$

---

<a id="9_structure/1_matching::lem::pair"></a>`lem::pair` << [2_groups/1_presentations::def::intersection](../2_groups/1_presentations.md#2_groups/1_presentations::def::intersection)

**Lemma (Pairs with equal images).**
Given cosets $Au,Bv$ in a group $H$ and a homomorphism $\pi:H\to D$, assume their image intersection has been computed. The entire coset of pairs with equal image can be constructed using only lifts and kernels. If one imposes a further condition on the image of this paired coset under another homomorphism, a solution coset contained in that image pulls back without another intersection.

**Proof.**

Apply [agreement](../2_groups/1_presentations.md#2_groups/1_presentations::lem::agreement) to the same map on the two operands, using the supplied intersection. This gives a paired coset $Lz$ including both independent kernels. For a further map $\sigma$, translate a known solution in $\sigma(L)\sigma(z)$ by $\sigma(z)^{-1}$, use [cosets](../2_groups/1_presentations.md#2_groups/1_presentations::lem::cosets) inside $L$ and restore $z$ on the right. Throughout, the allowed pairs stay in $Lz$. Replacing this set by the product of its projections could introduce new pairs. $\blacksquare$

---

<a id="9_structure/1_matching::lem::top"></a>`lem::top` << [def::available](#9_structure/1_matching::def::available), [2_groups/1_presentations::def::intersection](../2_groups/1_presentations.md#2_groups/1_presentations::def::intersection)

**Lemma (Location of a request).**
A direct intersection on an available product or a section of it uses one relative request. A compatible-table algorithm, or an affine-vector algorithm satisfying the source hypothesis of [vector](../7_vectors/6_affine.md#7_vectors/6_affine::thm::vector), requires just the short requests of its own bound over that product, with no further wreath level. A product $B$ of a bounded number of local groups within the position limit has a faithful action of degree
$$
                    (1+M_0)\mathfrak{s}(d,N)^{O(1)} .
$$

**Proof.**
Lift a direct intersection to the product as in [cosets](../2_groups/1_presentations.md#2_groups/1_presentations::lem::cosets), with $q=1$ and trivial $Z$. Take full preimages before forming any wreath product as in [wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath). Then [tables](../4_tables/4_match.md#4_tables/4_match::thm::tables) and [vector](../7_vectors/6_affine.md#7_vectors/6_affine::thm::vector) have exactly the asserted form. Project the answer to the desired section. The calculation leaves the current top intact.

For $B$ use the disjoint union of the actions of [local](#9_structure/1_matching::def::local). Thus degrees add, including for a diagonal in the square of one local group. A section can be handled by full preimages with its kernel on that same cover. In particular a quotient need not act faithfully on those points. The degree bound is for the ambient local group to which the test has been lifted. To impose equality on two coordinates retain the subgroup of pairs and both maps until after the diagonal test by [pair](#9_structure/1_matching::lem::pair). $\blacksquare$

---

## Common values on linked rows

<a id="9_structure/1_matching::def::rows"></a>`def::rows` << [def::available](#9_structure/1_matching::def::available), [def::local](#9_structure/1_matching::def::local)

**Definition (Row system).**
Let $H$ consist of a top value $q\in Q_H$ and local bijections $x_i(g)$ from fiber $i$ to fiber $i^q$ for rows $i$ in an explicit $Q_H$-set. The data determine $g$, and multiplication uses
$$
                      x_i(gh)=x_i(g)x_{i^g}(h).
$$
For each orbit identify the fibers using actual transporters in $H$. After identification each local map belongs to the image $B_i$ of the stabilizer of a fixed fiber. Suppose $Q_H$ is available and each $B_i$ is a local group or a specified section of a local group within the slot limit.

Let $A,B\le H$ project onto $Q_H$, and let $u$ have trivial top. For each side suppose its kernel on the top is a product over the parts of a $Q_H$-invariant partition of the rows. A part group acts on the fibers in that part and projects injectively to every member row. The partitions of $A$ and $B$ may differ. The problem is $A\cap Bu$.

The injectivity assumption is local to one part of one side. Within such a part, a top value and one prescribed row map determine every other row map if the proposed row is feasible. The two sides can prescribe different continuations from exactly the same row map. The component calculation below tests both continuations.

---

<a id="9_structure/1_matching::lem::partial"></a>`lem::partial` << [def::rows](#9_structure/1_matching::def::rows), [2_groups/1_presentations::def::table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table)

**Lemma (Partial assignments).**
Join rows that share a part on either side and take the connected components. At fixed top, choices on different components are independent. The top values admitting an assignment between a specified source and target component form a compatible table of cosets.

**Proof.**

1. **Independence.** Fix a lift of the top on each side, including the translate $u$ on the second. For that top the choices differ from the lifts by the respective independent part kernels on the source. Thus constraints on one part require its entire assignment to come from a single lift on that side, and impose no conditions on other parts of the same side. A component is a union of parts for both partitions.

2. **Composition.** Follow a partial assignment, the inverse of another ending on the same component, and a third assignment from the resulting source. The top values compose with the middle inverse. On each part the three full lifts for the corresponding side can be composed with that inverse. They are all in $A$ or all in $Bu$, and either set is ternary closed. The resulting maps agree on both sides. This proves table compatibility and ternary closure of each entry. The coset conclusion follows by the argument of [solution_coset](../2_groups/1_presentations.md#2_groups/1_presentations::lem::solution_coset). $\blacksquare$

---

<a id="9_structure/1_matching::lem::propagate"></a>`lem::propagate` << [def::rows](#9_structure/1_matching::def::rows), [2_groups/1_presentations::def::table](../2_groups/1_presentations.md#2_groups/1_presentations::def::table)

**Lemma (Computing one component entry).**
The component entry and generators for its local choices can be computed using compatible-table matching on available products and intersections there. The number of such steps is polynomial in the explicit row system. No local choice needs to be enumerated over all its possible group values.

**Proof.**

1. **Root and invariant.** Choose a root $a$ of the source component, try each possible target root and restrict the top to that transporter. In the identifications of [rows](#9_structure/1_matching::def::rows) start with the top and an arbitrary $B_a$-value at $a$ as parameter. The allowed parameters form a coset in $Q_H\times B_a$. Subsequent restrictions use [top](#9_structure/1_matching::lem::top). A fixed top and the full map on one row determine at most one full assignment on any one of its incident parts, by injectivity.

   Keep a ball $U$ of reached rows, initially $\{a\}$. The parameter coset $Lz$ determines a unique assignment on $U$ satisfying the tests so far. Its source subgroup fixes the root index and preserves $U$ as a set, since the graph of parts is invariant and a rooted ball is preserved. Store the assignments at $z$ and the induced homogeneous assignments on generators of $L$. They obey the multiplication rule on $L$ and from $L$ into $Lz$. At the root this holds by the parameter definition.

   In detail, if two lifts on one side have the same top, their product with the second inverted lies in the top kernel of that side. For the translated side the two right factors $u$ cancel. If the maps on row $i$ agree, this difference induces the identity there. The part containing $i$ acts injectively on that row, so its coordinate in the difference is the identity. The lifts agree on the whole part.

2. **Testing extendibility.** For a specified $i\in U$ and $j\in U^z$ impose $i\mapsto j$. In the source stabilizer of $i$ the top and assigned value at $i$ form a homomorphism by the multiplication rule. On a fixed transporter they give a coset in the corresponding product. Intersect that image with the analogous possible pairs at $i,j$ on each side and pull back within the parameter coset. The analogous cosets are obtained by taking a row transporter in $A$ or $Bu$, and the image on the top and row value of the source row stabilizer. All intersections use [top](#9_structure/1_matching::lem::top).

   These entries have the ternary property. A composition around an inverse agrees with the composed parameter on the known rows, and on each side the three lifts can be composed independently. Align the target by $z^{-1}$, apply [tables](../4_tables/4_match.md#4_tables/4_match::thm::tables) in $L$, then restore the alignment. This tests every row of $U$ together. Each surviving assigned row now extends separately to each incident part.

   More precisely, if $T_{ij}\subseteq Lz$ records the extendible parameters sending $i$ to $j$, use the table in $L$ with entries $T_{i,k^z}z^{-1}$ for $i,k\in U$. Its movement requirement is $i^l=k$ for $l\in L$. In a product around a middle inverse the factors $z^{-1}z$ cancel, so the aligned entries inherit the same compatibility. Right multiplication by $z$ restores the original coordinates.

3. **Computing proposals.** For a successful parameter lift its top arbitrarily on the given side and correct the specified row by the projection of that part kernel. Membership and a lift in this image use [maps](../2_groups/1_presentations.md#2_groups/1_presentations::lem::maps). All maps on that part are now uniquely fixed. This gives proposals from the row to every member of its incident parts. Compute them for a representative and for each generator times that representative. Taking differences gives homogeneous maps on the new source subgroup. These do not depend on a choice of lift because the maps on one member determine the whole part.

   Index a proposal by $(\sigma,i,P,k)$, where $\sigma\in\{A,B\}$ records the side, $i\in U$ is the starting row, $P$ is its part on that side, and $k\in P$ is the endpoint. Also include $(\mathrm{old},k)$ at every old endpoint $k\in U$. These are disjoint kinds of indices. The top moves the rows and parts and keeps the side and old markers. In particular even identical parts on the two sides give **different proposals**.

   For example take two rows, trivial top and a cyclic group $C$ of order three acting in each row. The two part groups $\{(g,g):g\in C\}$ and $\{(g,g^{-1}):g\in C\}$ have the same underlying part and both projections are injective. A value $g$ on row one gives proposals $g$ and $g^{-1}$ on row two. Equality forces $g=1$. Identifying the two indices just because their parts agree would lose this test.

   The maps on the indices obey the multiplication rule. Indeed composition of two lifts on the same side provides a lift for the composed parameter, and uniqueness at the starting row forces all the proposed values. Taking a difference with a fixed passing parameter gives the corresponding homogeneous maps. The rule for old values is the induction hypothesis.

4. **Testing consistency.** Use rows consisting of ordered pairs of proposals ending at the same row. For each prescribed image pair, impose equality of the two proposed maps. On the source stabilizer of the pair, the two values are a homomorphism into the square of the local group at their endpoint. Its coset on a fixed transporter has to meet the diagonal. Compute this by one local test on the square, using a section if needed, and pull back by [cosets](../2_groups/1_presentations.md#2_groups/1_presentations::lem::cosets). The equality entries are compatible by composition and inversion of equal maps. Align and apply [tables](../4_tables/4_match.md#4_tables/4_match::thm::tables) once more on the parameter group.

   In this step the parameter group and the diagonal test have different roles. The first remains inside $Q_H\times B_a$. On a transporter of a pair of proposals we map its source stabilizer into $B_k^2$ for their common endpoint $k$. After the diagonal test in that square the allowed image coset is already a subcoset of the image being tested. Pulling it back requires only its generators, lifts and the kernel. No additional local factor has to be retained at the next round.

   Every successful parameter now gives a unique assignment on the enlarged ball. Conversely a valid assignment can never have conflicting proposals. Since old proposals were included, old values are preserved. Restrict the stored actions to the new subgroup and representative. This proves the invariant for the next round. After a round without increase the entire component is tested, including all edges within the last ball. At most one more than the number of rows many rounds suffice.

5. **Branch union.** Project to the top and combine all successful root branches by [partial](#9_structure/1_matching::lem::partial) and [cosets](../2_groups/1_presentations.md#2_groups/1_presentations::lem::cosets). Keep the projected membership data of each successful branch. For any specified successful top value one may find its branch by membership and recover its assignment from the representative and the stored generator maps.

   Let a successful branch have parameter coset $Lz$. Compute the kernel of the top map on $L$ and evaluate its generators by the stored homogeneous assignments. This supplies all homogeneous choices on the component at top identity. Indeed multiplying a branch representative on the left by any such choice preserves its root image and all tests. Conversely differences of assignments with the same top are homogeneous choices. This proves equality of the two groups. One successful branch suffices for the full local kernel. $\blacksquare$

---

<a id="9_structure/1_matching::thm::diagonal"></a>`thm::diagonal` << [def::rows](#9_structure/1_matching::def::rows), [def::available](#9_structure/1_matching::def::available), [2_groups/1_presentations::def::intersection](../2_groups/1_presentations.md#2_groups/1_presentations::def::intersection)

**Theorem (Independent linked parts).**
The intersection $A\cap Bu$ can be computed by a polynomial number of applications of the table solver and the intersection requests of [top](#9_structure/1_matching::lem::top), and polynomially many ordinary operations on the supplied groups. No recursive ordinary task is required.

**Proof.**

1. **Component tests.** By [propagate](#9_structure/1_matching::lem::propagate) compute every component entry of [partial](#9_structure/1_matching::lem::partial). Use [tables](../4_tables/4_match.md#4_tables/4_match::thm::tables) on these entries in $Q_H$. If the answer is empty, no global match exists. Otherwise lift its top representative by recovering one assignment in each component. They combine independently at fixed top. Do the same for each source generator times the representative and take differences.

2. **Source kernels.** Adjoin the independent source kernels on components from [propagate](#9_structure/1_matching::lem::propagate). Each generator used is in the answer after the appropriate translation, the top image is full and the whole source kernel is included. This gives precisely the required coset. When there are no rows, only the top condition remains.

   Explicitly, if the top answer is $Q' q_0$, recover a full assignment $a_0$ over $q_0$ and an assignment $a_l$ over $l q_0$ for each generator $l$ of $Q'$. Use $a_l a_0^{-1}$ as the lifted generator. For any other successful assignment its difference with $a_0$ lies over a product of these $l$. After cancelling the corresponding product of lifts only the component kernels remain. Restore $a_0$ as the final representative.

3. **Cost.** All balls, proposals and pairs are polynomial in the row count. At each step the source parameter group stays inside the original top times one local group, and lifts to it use the stored maps, so intersection requests of the table solver can be forwarded by [top](#9_structure/1_matching::lem::top). The action of the top on the rows and the possible nonfaithfulness of local maps do not require a larger parameter group. $\blacksquare$
