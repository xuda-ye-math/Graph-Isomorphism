---
namespace: 11_bounds/2_reduction
imports:
  - ../1_model/2_machine.md
  - ../2_groups/1_presentations.md
  - ../2_groups/3_services.md
  - ../4_tables/2_wreath.md
  - ../7_vectors/1_slots.md
  - ../7_vectors/4_sources.md
  - ../7_vectors/6_affine.md
  - ../8_height/3_closure.md
  - ../9_structure/1_matching.md
  - ../9_structure/2_layers.md
  - ../9_structure/3_alignment.md
  - ../9_structure/4_common.md
  - ../10_abelian/1_equations.md
  - ../10_abelian/2_homogeneous.md
  - ../10_abelian/3_preliminary.md
  - 1_tasks.md
---

# Costs of one structural reduction

We bound both the cost of one reduction and the sizes of the calls that leave it. The action used to bound the vector weights is always the current permutation cover, including any independent copies already introduced.

## Current tops and record sizes

<a id="11_bounds/2_reduction::def::pass"></a>`def::pass` << [9_structure/1_matching::def::ordinary](../9_structure/1_matching.md#9_structure/1_matching::def::ordinary), [9_structure/1_matching::def::local](../9_structure/1_matching.md#9_structure/1_matching::def::local), [2_groups/3_services::def::wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath), [11_bounds/1_tasks::def::scale](1_tasks.md#11_bounds/1_tasks::def::scale), [9_structure/1_matching::def::available](../9_structure/1_matching.md#9_structure/1_matching::def::available)

**Definition (One structural reduction).**
Use the task tree of [scale](1_tasks.md#11_bounds/1_tasks::def::scale) on an input of measure $N$, with initial top $Q$, initial local log order bound $M_0$ and $H\in\widehat\Gamma_d$. Take the permutation covers of [covers](1_tasks.md#11_bounds/1_tasks::lem::covers) for all tasks C, V and R. Call the entire computation, up to its requests of [available](../9_structure/1_matching.md#9_structure/1_matching::def::available), one structural reduction.

For this reduction an external request is an ordinary intersection in a section of
$$
                (J\times B\times Z)\wr S_q,\qquad 1\le q\le d .
$$
Here $J$ is a current top or a section used at such a top, $B$ is a product of a bounded number of local groups on at most $M_0$ positions each, and $Z$ has the size bound of [wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath). We permit trivial factors. For a request in a section of a current top one can use full preimages and choose the entire current top as $J$.

---

<a id="11_bounds/2_reduction::lem::data"></a>`lem::data` << [def::pass](#11_bounds/2_reduction::def::pass), [9_structure/1_matching::def::available](../9_structure/1_matching.md#9_structure/1_matching::def::available)

**Lemma (Sizes and groups in a reduction).**
The actual groups and the ambient groups for external requests lie in $\widehat\Gamma_d$. The number of structural tasks is polynomial in $N$. Each compressed record supplied to a relative algorithm and each external request has size $\mathfrak{q}_d^{O(1)}N^{O(1)}$. One may take
$$
          \log |J|\le\log|Q|+(d+2+\log N)^{O(1)}+M_0 .
$$
For $Q=1$ such a $J$ has a computable cyclic normal subgroup $A$, possibly trivial, with $\log|J/A|\le(d+2+\log N)^{O(1)}$.

**Proof.**

1. **Group class and domains.** All the group operations in [covers](1_tasks.md#11_bounds/1_tasks::lem::covers) on actual groups use subgroups, images, products and extensions. Hence [section](../2_groups/1_presentations.md#2_groups/1_presentations::lem::section) applies also to the restriction on cyclic factors. Independent copies use the given image groups.

   In a small-domain reset the group on a simple layer is an actual stabilizer image with its specified conjugation maps. In particular each local $B_i$ uses at most $M_0$ copies of $\Delta(T)$ by [path](1_tasks.md#11_bounds/1_tasks::lem::path). The auxiliary $Z$ of [tables](../4_tables/2_wreath.md#4_tables/2_wreath::thm::tables) is a section of a product of actual groups. The extra symmetric group has degree at most $d$. Larger formal groups introduced by the mixed calculations are never passed as actual groups.

   In the wreath product the base is a direct product of groups in the class, and the permutation quotient $S_q$ is in the class since $q\le d$. The assertion applies to their sections even with unrestricted cover denominators.

2. **Domain sizes.** The task count and every mass are polynomial in $N$ by [count](1_tasks.md#11_bounds/1_tasks::lem::count). Let $s$ be the maximum local part size and $m$ the current mass. At a reset all nonabelian positions occur in the participating simple layers. Their number is polynomial in $N$, since every simple factor contributes at least one to the layer mass. In a nonprincipal affine reset the number of positions is at most the elementary layer dimension, bounded by the corresponding abelian charges.

   A reset can have many positions. There are at most a constant number of copies **per participating position** in any one reset, including the copies for the paired upper groups. Each position uses at most $\mathfrak{q}_d^{512}$ points from $\Delta(T)$, or the natural alternating domain. Grouping several positions into one part adds their sizes. Thus each new part has size $\mathfrak{q}_d^{O(1)}N^{O(1)}$. This also bounds $sm$ immediately after a reset or at the root.

   Between resets write $(s',m')$ for the corresponding child data. For ordinary quotients the largest part does not grow and $m'\le2048m$ by [transitions](1_tasks.md#11_bounds/1_tasks::lem::transitions). For a principal equation let $j$ count supporters of each type. By [support](../10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::lem::support) and the elementary-layer bound of [transitions](1_tasks.md#11_bounds/1_tasks::lem::transitions),
   $$
          jzu\log p\le2048m,\qquad s'\le js,\qquad m'\le zu\log p .
   $$
   The first inequality uses the entire supporting layer, which may be larger than the simple quotient defining this equation. The other two hold for both the R child and each V child. Thus $s'm'\le2048sm$ on C and R edges without a reset.

   On V edges each new part is at most the old part and the mass does not increase. By [path](1_tasks.md#11_bounds/1_tasks::lem::path) the stretch from the latest reset or the root contains $k=O(\log N)$ C and R nodes, so its multiplier for $sm$ is at most $2048^k=N^{O(1)}$. Each retained local part has mass or charge at least one. Hence $sm$ bounds the total local degree. At a split only $b\le u\le m$ points are added to the top. Summed over the tasks these additions are polynomial in $N$.

   Consequently degrees, squared degrees, field characteristics, dimensions and actual record lengths are $\mathfrak{q}_d^{O(1)}N^{O(1)}$. Presentations with arbitrary denominators have compressed generator lists on these same domains. An internal prime divides the order of the current cover and is at most its degree. Elementary dimensions are at most its squared degree and V edges do not increase the vector dimension. In a short request $q\le d$ and replacing $N$ by $\mathfrak{q}_d^{O(1)}N^{O(1)}$ changes the domain bound for $Z$ only by adjusting its absolute exponents. A wreath lift therefore preserves this bit-size estimate.

3. **Current top.** Restrictions and quotients do not increase log order. By [split](../10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::prop::split) a V-to-V edge keeps the old top, while the edge to an attached R replaces $L/K$ by $L/K'$. The added kernel $K/K'$ has log order at most $32\eta\log b$ by [primitive_kernel](../9_structure/1_matching.md#9_structure/1_matching::lem::primitive_kernel). Since $b\le u\le m$, we have $\log b=O(\log N)$. There are only $O(\log N)$ R nodes on a path, so the total increase before a terminal extension is at most $(d+2+\log N)^{O(1)}$.

   A terminal homogeneous computation can use the entire terminal group as the last top. Its additional kernel $K$ is a section of an initial local factor by [path](1_tasks.md#11_bounds/1_tasks::lem::path), so $\log|K|\le M_0$. By [cyclic](../10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::lem::cyclic) it has a cyclic subgroup $A$ normal in the terminal group with $\log|K/A|\le64\eta\log(u+1)$ for the simple dimension $u$. There is no further structural recursion from this terminal group.

   When $Q=1$, use this $A$ or the trivial group before any terminal extension. Under a subgroup restriction take the intersection with $A$ by taking a kernel of the quotient map, and under a quotient take its image. These give exactly the asserted size bounds. $\blacksquare$

---

## Sources and service calls

<a id="11_bounds/2_reduction::prop::origin"></a>`prop::origin` << [7_vectors/4_sources::def::weight](../7_vectors/4_sources.md#7_vectors/4_sources::def::weight), [def::pass](#11_bounds/2_reduction::def::pass), [7_vectors/4_sources::def::source](../7_vectors/4_sources.md#7_vectors/4_sources::def::source)

**Proposition (Sources for the structural reduction).**
Use a structural reduction of input measure $N$. The homogeneous leaves in its relative vector computations arise from elementary normal sections on at most $\mathfrak{q}_d^{O(1)}N^{O(1)}$ points. At a leaf of dimension $m$ with $\log m\le d^5$, every mixed computation on a coordinate of the fourth tensor power satisfies
$$
                 \omega=O(\log(N+2)+r_d^2).
$$
This bound is per computation.

**Proof.**

1. **Choosing a new source.** At the start of each elementary step $E/E'$ of [layer](../10_abelian/1_equations.md#10_abelian/1_equations::def::layer) take the current cover $\sigma:\widetilde H\to H$ from [covers](1_tasks.md#11_bounds/1_tasks::lem::covers). Both $E,E'$ are normal in $H$ since the construction uses whole orbits, primary parts and prime powers. This also holds for the centers in a preliminary task. The natural map
   $$
          \sigma^{-1}(E)/\sigma^{-1}(E')\ \longrightarrow\ E/E'
   $$
   is a conjugation-equivariant isomorphism. The domain of the current cover has $\mathfrak{q}_d^{O(1)}N^{O(1)}$ points by [data](#11_bounds/2_reduction::lem::data). This includes any independent copies made before the step. Keep this source while following one equation, and start afresh at a new elementary step.

2. **Following the three vector calls.** In [equation](../10_abelian/1_equations.md#10_abelian/1_equations::prop::equation) the linear action on the defect is conjugation by the first entry of the pair. Lift the first projection to a subgroup of the cover. Taking a simple quotient, restricting after an answer, and lifting a subgroup of a linear image back to its preimage all preserve the description of [source](../7_vectors/4_sources.md#7_vectors/4_sources::def::source). Translations do not affect this description.

   - **Trivial kernel action.** The linear part then descends to the restricted top. Lift any further restriction through that top.
   - **Nonprincipal case.** In [nonprincipal](../10_abelian/1_equations.md#10_abelian/1_equations::prop::nonprincipal) the summand $V_O$ is invariant under the stabilizer of $O$. The action through $B_O$ pulls back to this summand.
   - **Principal case.** In [principal](../10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::prop::principal) take $V_\alpha$ under its stabilizer and then the joint image on the top and component. The vector children in [split](../10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::prop::split) use further stabilizers, summands and joint images. Thus the linear action in the terminal cyclic case still pulls back, including a trivial kernel.

   These are all the relative vector calls of the structural algorithm. Preliminary intersection tasks start their own structural steps. Within the relative solver of [vector](../7_vectors/6_affine.md#7_vectors/6_affine::thm::vector), simple quotients and linear kernels have the same pullback property. A principal cocycle changes only the input vectors. The decomposition in [chief_split](../7_vectors/1_slots.md#7_vectors/1_slots::lem::chief_split) uses scalar extension and invariant summands under stabilizers. This gives the required source for every homogeneous leaf before taking a tensor power.

3. **Charging positions.** By [inherit](../7_vectors/4_sources.md#7_vectors/4_sources::lem::inherit) the restrictions, scalar extensions and subquotients above preserve the source domain. Let $a$ be its degree and $N'$ the size of the relative input. Both are at most $\mathfrak{q}_d^{O(1)}N^{O(1)}$. Apply [weights](../7_vectors/4_sources.md#7_vectors/4_sources::lem::weights) to each leaf as in [vector](../7_vectors/6_affine.md#7_vectors/6_affine::thm::vector), using $m\le (N')^{O(1)}$. We get

   $$
       \omega=O(\log(a+2)+\log N')
             =O(1+\log \mathfrak{q}_d+\log N)
             =O(\log(N+2)+r_d^2).
   $$

   The estimate is applied individually to each call. The next proposition sums their costs using a separate bound on the number of calls. $\blacksquare$

---

<a id="11_bounds/2_reduction::prop::pass"></a>`prop::pass` << [def::pass](#11_bounds/2_reduction::def::pass)

**Proposition (Costs and location of external calls).**
One structural reduction requires at most
$$
       \mathfrak{e}_d^{O(1)}N^{O(1)}\ \text{work outside external requests},
       \qquad \mathfrak{q}_d^{O(1)}N^{O(1)}\ \text{external requests}.
$$
The size and order estimates of [data](#11_bounds/2_reduction::lem::data) hold for their full preimage presentations in the indicated ambient groups.

**Proof.**

1. **Height calculations.** Apply [compute](../8_height/3_closure.md#8_height/3_closure::thm::compute) on the actual groups. These computations use no external requests. The maximal support searches and comparisons of potentials in [second](../9_structure/4_common.md#9_structure/4_common::thm::second) are polynomial in the presented domains apart from the height calculations.

2. **Nonabelian steps.** Use the recursion and restoration of [layer](../9_structure/2_layers.md#9_structure/2_layers::prop::layer), [first](../9_structure/2_layers.md#9_structure/2_layers::prop::first) and [second](../9_structure/4_common.md#9_structure/4_common::thm::second). Their external operations are direct intersections and table matches in the current top and products with local groups. In the linked-row calculation [propagate](../9_structure/1_matching.md#9_structure/1_matching::lem::propagate) the parameter is a top value and one root map. For a further row, the pair consisting of the top and the proposed local map is a homomorphic image of the stabilizer of that row. Its consistency is imposed by pullback of a single test. Comparisons of two proposals use one diagonal in a local square. No list of all previous proposals is adjoined as independent group coordinates.

   The main-letter constraints of [align](../9_structure/3_alignment.md#9_structure/3_alignment::prop::align) use the same procedure on the induced sections of the row groups. One uses the image of the original side's full row projection after alignment. In these applications a local diagonal is an ordinary request in a product of two local groups. Thus the required number of local factors in any one ambient request is bounded by an absolute constant.

3. **Abelian steps.** In [equation](../10_abelian/1_equations.md#10_abelian/1_equations::prop::equation) a trivial kernel action uses affine transport in a restricted top. The independent copies use the top table of [copies](../10_abelian/1_equations.md#10_abelian/1_equations::lem::copies). Nonprincipal equations use affine transport on one local stabilizer image by [nonprincipal](../10_abelian/1_equations.md#10_abelian/1_equations::prop::nonprincipal). Principal equations give [principal](../10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::prop::principal), followed by [split](../10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::prop::split). In its cyclic case use ordinary vector transport in the terminal top itself.

   The preliminary procedures of [direct](../10_abelian/3_preliminary.md#10_abelian/3_preliminary::lem::direct) and [aggregate](../10_abelian/3_preliminary.md#10_abelian/3_preliminary::lem::aggregate) use top and local intersections. In the aggregate case one local image contains the action on all $ba$ simple positions of the split, where $a$ is the number per summand. Its total is bounded by $M_0$. The original coupled subgroups remain the input cosets, even when the ambient action has been enlarged. The preliminary children and the doubled quotient comparisons belong to the structural tree already counted in [data](#11_bounds/2_reduction::lem::data).

4. **Substitution.** In these procedures submit every direct intersection on an available product as it stands, with $q=1$ and $Z=1$. For table and vector computations substitute [tables](../4_tables/2_wreath.md#4_tables/2_wreath::thm::tables) and [vector](../7_vectors/6_affine.md#7_vectors/6_affine::thm::vector). The result is an external request of exactly the displayed shape in [pass](#11_bounds/2_reduction::def::pass), by lifting sections before taking the wreath product. There is a single wreath operation per request. All top intersections use the request convention of [top](../9_structure/1_matching.md#9_structure/1_matching::lem::top).

5. **Number and size of calls.** Store the immediate generator images on the current domains. Recompute images of new generators by membership programs, keeping consecutive quotient maps separately. This avoids repeated expansion of words through an entire history.

   - **Propagation.** For [propagate](../9_structure/1_matching.md#9_structure/1_matching::lem::propagate) count component pairs, root images, radii, row pairs and pairs of proposals with their images. With $k$ rows a proposal carries either $(\sigma,i,P_0,j)$ for a side, starting row, incident part and endpoint, or $(\mathrm{old},j)$ for a previously assigned value. There are at most $2k^2+k$ proposal indices, since each row has only one incident part per side. Taking pairs and their prescribed images uses at most $(2k^2+k)^4$ combinations before any consistency test. The side labels remain distinct even if the two partitions agree.
   - **Alignment.** For [one](../9_structure/3_alignment.md#9_structure/3_alignment::lem::one) count classes, root images, row pairs and lifts. Each strict round in [align](../9_structure/3_alignment.md#9_structure/3_alignment::prop::align) or [stabilize](../9_structure/4_common.md#9_structure/4_common::lem::stabilize) at least halves one group order. The sum of squared degrees bounds the number of such rounds.
   - **Abelian layers.** At an abelian step count elementary layers, composition factors, supporter comparisons, types, blocks and their images. Both loops of [cyclic](../10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::lem::cyclic) have at most the squared degree many strict changes. The candidate search of [heavy](../10_abelian/3_preliminary.md#10_abelian/3_preliminary::thm::heavy) uses at most this many minimal normal subgroups.

   These are a fixed number of nested scans of polynomial lists at each task. Each uses the record bounds of [data](#11_bounds/2_reduction::lem::data). They include calls on already computed table entries, with the construction of each entry charged separately. Thus there are $\mathfrak{q}_d^{O(1)}N^{O(1)}$ direct or relative calls in all. The enumeration inside a mixed transport issues no further structural requests. By [compute](../8_height/3_closure.md#8_height/3_closure::thm::compute) the heights and all price comparisons take $\mathfrak{q}_d^{O(1)}N^{O(1)}$ work in total.

   By [origin](#11_bounds/2_reduction::prop::origin) the factor $2^{O(\Omega)}$ in each relative vector computation is $\mathfrak{q}_d^{O(1)}N^{O(1)}$. Since $r_d^2=O(d)$, work per relative call is consequently $\mathfrak{e}_d^{O(1)}N^{O(1)}$. The short request count per call is $\mathfrak{q}_d^{O(1)}N^{O(1)}$ independently of this larger work estimate. The bounds now follow by [substitution](../1_model/2_machine.md#1_model/2_machine::lem::substitution) and [rates](../2_groups/3_services.md#2_groups/3_services::lem::rates). The number of calls multiplies the respective local and external bounds separately. Only the latter count will multiply the cost of solving the external instances. $\blacksquare$
