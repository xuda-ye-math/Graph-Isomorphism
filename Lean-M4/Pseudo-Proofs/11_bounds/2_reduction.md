---
namespace: 11_bounds/2_reduction
imports:
  - ../1_model/2_machine.md
  - ../2_groups/1_presentations.md
  - ../2_groups/3_services.md
  - ../2_groups/5_compact.md
  - ../4_tables/4_match.md
  - ../7_vectors/4_sources.md
  - ../7_vectors/5_entries.md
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

We bound both the cost of one reduction and the sizes of the calls that leave it. For a vector calculation the permutation source is the current cover, including the independent copies already introduced. The request itself may have a large presentation. We control separately the smaller faithful action used at the next stage.

## Current tops and record sizes

<a id="11_bounds/2_reduction::def::pass"></a>`def::pass` << [9_structure/1_matching::def::ordinary](../9_structure/1_matching.md#9_structure/1_matching::def::ordinary), [9_structure/1_matching::def::local](../9_structure/1_matching.md#9_structure/1_matching::def::local), [2_groups/3_services::def::wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath), [11_bounds/1_tasks::def::scale](1_tasks.md#11_bounds/1_tasks::def::scale), [9_structure/1_matching::def::available](../9_structure/1_matching.md#9_structure/1_matching::def::available)

**Definition (One structural reduction).**
Use the task tree of [scale](1_tasks.md#11_bounds/1_tasks::def::scale) on compact input of measure $N$ at scale $b_0$, with initial top $Q$, initial local log order bound $M_0$ and $H\in\widehat\Gamma_d$. Take the permutation covers of [covers](1_tasks.md#11_bounds/1_tasks::lem::covers) for all tasks C, V and R. Call the entire computation, up to its requests of [available](../9_structure/1_matching.md#9_structure/1_matching::def::available), one structural reduction.

For this reduction an external request is an ordinary intersection in a section of
$$
                (J\times B\times Z)\wr W,\qquad W\le S_q,\quad W\in\widehat\Gamma_d,\quad 1\le q\le(d+2)^{O(1)}.
$$
Here $J$ is a current top or a section used at such a top, $B$ is a product of a bounded number of local groups on at most $M_0$ positions each, and $Z$ has the size bound of [wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath). We permit trivial factors. For a request in a section of a current top one can use full preimages and choose the entire current top as $J$.

---

<a id="11_bounds/2_reduction::lem::data"></a>`lem::data` << [def::pass](#11_bounds/2_reduction::def::pass), [9_structure/1_matching::def::available](../9_structure/1_matching.md#9_structure/1_matching::def::available)

**Lemma (Sizes and groups in a reduction).**
The actual groups and the ambient groups for external requests lie in $\widehat\Gamma_d$. The number of structural tasks, their total cover degrees, the elementary dimensions, the degrees of all their permutation sources and the degrees of the covers for external requests are $b_0^{O(1)}$. Each compressed record supplied to a relative algorithm and each external request has size $(\mathfrak q_d b_0)^{O(1)}$. The supplied faithful degrees of the auxiliary groups satisfy
$$
        \deg B\le(1+M_0)\mathfrak{s}(d,b_0)^{O(1)},\qquad
        \deg Z\le\mathfrak{s}(d,b_0)^{O(1)}.
$$
One may take
$$
          \log |J|\le\log|Q|+(d+2+\log b_0)^{O(1)}+M_0 .
$$
For $Q=1$ such a $J$ has a computable cyclic normal subgroup $A$, possibly trivial, with $\log|J/A|\le(d+2+\log b_0)^{O(1)}$.

**Proof.**

1. **Group class and domains.** All the group operations in [covers](1_tasks.md#11_bounds/1_tasks::lem::covers) on actual groups use subgroups, images, products and extensions. Hence [section](../2_groups/1_presentations.md#2_groups/1_presentations::lem::section) applies also to the restriction on cyclic factors. Independent copies use the given image groups.

   At a reset the group on a simple layer is an actual stabilizer image with its specified conjugation maps. In particular each local $B_i$ uses at most $M_0$ copies of $Y(T)$ by [path](1_tasks.md#11_bounds/1_tasks::lem::path). The bounded product $B$ acts on the disjoint union of the compact domains by [top](../9_structure/1_matching.md#9_structure/1_matching::lem::top). This gives the stated bound with a single power of $1+M_0$.

   The auxiliary bases $Z$ used by [tables](../4_tables/4_match.md#4_tables/4_match::thm::tables) are products of actual images, with the faithful domains of [wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath). The row group $W$ is symmetric on at most $d$ points or an actual subgroup image in the prescribed class. Thus the extension of the base by $W$ stays in that class, including for $q>d$. This concerns the quotient groups. There is no bound on the composition types in a presenting denominator.

2. **Domain sizes.** The task count and every mass are polynomial in $b_0$ by [count](1_tasks.md#11_bounds/1_tasks::lem::count). Let $s$ be the maximum local part size and $m$ the current mass. At a reset all nonabelian positions occur in the participating simple layers. Their number is polynomial in $b_0$, since every simple factor contributes at least one to the layer mass. In a nonprincipal affine reset the number of positions is at most the elementary layer dimension, bounded by the corresponding abelian charges.

   A reset can have many positions. There are at most a constant number of copies **per participating position** in any one reset, including the copies for the paired upper groups. Each position uses at most $3d\log d$ points from $Y(T)$ by [small_action](../2_groups/5_compact.md#2_groups/5_compact::lem::small_action). Access to $\Delta(T)$ for constructing these maps is charged to local work. Grouping several positions into one part adds their sizes. Thus each new part has size $b_0^{O(1)}$. This also bounds $sm$ immediately after a reset or at the root.

   Between resets write $(s',m')$ for the corresponding child data. For ordinary quotients the largest part does not grow and $m'\le2048m$ by [transitions](1_tasks.md#11_bounds/1_tasks::lem::transitions). For a principal equation let $j$ count supporters of each type. By [support](../10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::lem::support) and the elementary-layer bound of [transitions](1_tasks.md#11_bounds/1_tasks::lem::transitions),
   $$
          jzu\log p\le2048m,\qquad s'\le js,\qquad m'\le zu\log p .
   $$
   The first inequality uses the entire supporting layer, which may be larger than the simple quotient defining this equation. The other two hold for both the R child and each V child. Thus $s'm'\le2048sm$ on C and R edges without a reset.

   On V edges each new part is at most the old part and the mass does not increase. By [path](1_tasks.md#11_bounds/1_tasks::lem::path) the stretch from the latest reset or the root contains $k=O(\log b_0)$ C and R nodes, so its multiplier for $sm$ is at most $2048^k=b_0^{O(1)}$. Each retained local part has mass or charge at least one. Hence $sm$ bounds the total local degree. At a split only $b\le u\le m$ points are added to the top. Summed over the tasks these additions are polynomial in $b_0$.

   This proves a $b_0^{O(1)}$ bound on every cover degree, including the intermediate paired covers, which use only a bounded number of copies at a time. A cover of degree $e$ has log order at most $e^2$. An elementary section of its image has dimension at most this number and characteristic at most $d$ by [section](../2_groups/1_presentations.md#2_groups/1_presentations::lem::section). The V steps only decrease dimensions. Every source employed below uses such a current cover.

   An arbitrary denominator has compressed generators on this same domain. Keep the images of the current generators and compute the next ones by evaluating membership programs. The local lists and computations in [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic) may cost $(\mathfrak q_d b_0)^{O(1)}$ bits. The corresponding size parameter $N'$ still satisfies $\log N'=O(r_d^2+\log b_0)$ by [rates](../2_groups/3_services.md#2_groups/3_services::lem::rates). Thus even after the table and vector substitutions the bound for $\deg Z$ uses only $\mathfrak{s}(d,b_0)^{O(1)}$.

   Write $e_J$ for the degree of the selected cover of $J$. Lift sections as in [wreath](../2_groups/3_services.md#2_groups/3_services::def::wreath). A cover on $q(e_J+\deg B+\deg Z+1)$ points suffices, including a block label in every copy. All these degrees are $b_0^{O(1)}$. This proves the degree and record estimates claimed above.

3. **Current top.** Restrictions and quotients do not increase log order. By [split](../10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::prop::split) a V-to-V edge keeps the old top, while the edge to an attached R replaces $L/K$ by $L/K'$. The added kernel $K/K'$ has log order at most $32\eta\log b$ by [primitive_kernel](../9_structure/1_matching.md#9_structure/1_matching::lem::primitive_kernel). Since $b\le u\le m$, we have $\log b=O(\log b_0)$. There are only $O(\log b_0)$ R nodes on a path, so the total increase before a terminal extension is at most $(d+2+\log b_0)^{O(1)}$.

   A terminal homogeneous computation can use the entire terminal group as the last top. Its additional kernel $K$ is a section of an initial local factor by [path](1_tasks.md#11_bounds/1_tasks::lem::path), so $\log|K|\le M_0$. By [cyclic](../10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::lem::cyclic) it has a cyclic subgroup $A$ normal in the terminal group with $\log|K/A|\le64\eta\log(u+1)$ for the simple dimension $u$. There is no further structural recursion from this terminal group.

   When $Q=1$, use this $A$ or the trivial group before any terminal extension. Under a subgroup restriction take the intersection with $A$ by taking a kernel of the quotient map, and under a quotient take its image. These give exactly the asserted size bounds. $\blacksquare$

---

## Sources and service calls

<a id="11_bounds/2_reduction::prop::origin"></a>`prop::origin` << [7_vectors/5_entries::def::oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle), [def::pass](#11_bounds/2_reduction::def::pass), [7_vectors/4_sources::def::source](../7_vectors/4_sources.md#7_vectors/4_sources::def::source)

**Proposition (Sources for the structural reduction).**
In a structural reduction at scale $b_0$ every relative affine computation has a linear part from a permutation source on at most $b_0^{O(1)}$ points. This gives the source hypothesis in [oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle) for every ordinary call.

**Proof.**

1. **Choosing a new source.** At the start of each elementary step $E/E'$ of [layer](../10_abelian/1_equations.md#10_abelian/1_equations::def::layer) take the current cover $\sigma:\widetilde H\to H$ from [covers](1_tasks.md#11_bounds/1_tasks::lem::covers). Both $E,E'$ are normal in $H$ since the construction uses whole orbits, primary parts and prime powers. This also holds for the centers in a preliminary task. The natural map
   $$
          \sigma^{-1}(E)/\sigma^{-1}(E')\ \longrightarrow\ E/E'
   $$
   is a conjugation-equivariant isomorphism. The domain of the current cover has $b_0^{O(1)}$ points by [data](#11_bounds/2_reduction::lem::data). This includes any independent copies made before the step. Keep this source while following one equation, and start afresh at a new elementary step.

2. **Following the three vector calls.** In [equation](../10_abelian/1_equations.md#10_abelian/1_equations::prop::equation) the linear action on the defect is conjugation by the first entry of the pair. Lift the first projection to a subgroup of the cover. Taking a simple quotient, restricting after an answer, and lifting a subgroup of a linear image back to its preimage all preserve the description of [source](../7_vectors/4_sources.md#7_vectors/4_sources::def::source). Translations do not affect this description.

   - **Trivial kernel action.** The linear part then descends to the restricted top. Lift any further restriction through that top.
   - **Nonprincipal case.** In [nonprincipal](../10_abelian/1_equations.md#10_abelian/1_equations::prop::nonprincipal) the summand $V_O$ is invariant under the stabilizer of $O$. The action through $B_O$ pulls back to this summand.
   - **Principal case.** In [principal](../10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::prop::principal) take $V_\alpha$ under its stabilizer and then the joint image on the top and component. The vector children in [split](../10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::prop::split) use further stabilizers, summands and joint images. Thus the linear action in the terminal cyclic case still pulls back, including a trivial kernel.

   These are all the relative vector calls of the structural algorithm. Preliminary intersection tasks start their own structural steps. Restrictions of a top coset may be adaptive. In each case take the inverse image of the subgroup just obtained, keeping the original kernel of the presentation.

3. **The ordinary calls.** By [inherit](../7_vectors/4_sources.md#7_vectors/4_sources::lem::inherit) the linear kernel calculation and passage to a faithful simple image in [vector](../7_vectors/6_affine.md#7_vectors/6_affine::thm::vector) preserve the module source. In a principal equation only the two input vectors change. In [affine_table](../7_vectors/6_affine.md#7_vectors/6_affine::prop::affine_table) the stabilizer of a summand acts on that simple summand. Take the preimage of this stabilizer at the original source and the indicated submodule. In [conjugates](../7_vectors/6_affine.md#7_vectors/6_affine::lem::conjugates) the comparison is made in this whole stabilizer before the condition on the cycle. In the listed case there is no ordinary call. This gives the same source bound throughout.

   To use a common size bound one may enlarge the measure of an individual call to the greater of its record length and $N$. This keeps both the source and the record polynomial in $\mathfrak q_d N$. It changes no actual inputs. Each call is charged separately below. $\blacksquare$

---

<a id="11_bounds/2_reduction::prop::pass"></a>`prop::pass` << [7_vectors/5_entries::def::oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle), [def::pass](#11_bounds/2_reduction::def::pass)

**Proposition (Costs and location of external calls).**
Fix any implementation of [oracle](../7_vectors/5_entries.md#7_vectors/5_entries::def::oracle) with exponent $\mathsf F(d)$. One structural reduction requires at most
$$
       2^{O(\mathsf F(d))}N^{O(1)}\ \text{work outside external requests},
       \qquad b_0^{O(1)}\ \text{external requests}.
$$
The size and order estimates of [data](#11_bounds/2_reduction::lem::data) hold for their full preimage presentations in the indicated ambient groups.

**Proof.**

1. **Height calculations.** Apply [compute](../8_height/3_closure.md#8_height/3_closure::thm::compute) on the actual groups. These computations use no external requests. The maximal support searches and comparisons of potentials in [second](../9_structure/4_common.md#9_structure/4_common::thm::second) are polynomial in the presented domains apart from the height calculations.

2. **Nonabelian steps.** Use the recursion and restoration of [layer](../9_structure/2_layers.md#9_structure/2_layers::prop::layer), [first](../9_structure/2_layers.md#9_structure/2_layers::prop::first) and [second](../9_structure/4_common.md#9_structure/4_common::thm::second). Their external operations are direct intersections and table matches in the current top and products with local groups. In the linked-row calculation [propagate](../9_structure/1_matching.md#9_structure/1_matching::lem::propagate) the parameter is a top value and one root map. For a further row, the pair consisting of the top and the proposed local map is a homomorphic image of the stabilizer of that row. Its consistency is imposed by pullback of a single test. Comparisons of two proposals use one diagonal in a local square. No list of all previous proposals is adjoined as independent group coordinates.

   The main-letter constraints of [align](../9_structure/3_alignment.md#9_structure/3_alignment::prop::align) use the same procedure on the induced sections of the row groups. One uses the image of the original side's full row projection after alignment. In these applications a local diagonal is an ordinary request in a product of two local groups. Thus the required number of local factors in any one ambient request is bounded by an absolute constant.

3. **Abelian steps.** In [equation](../10_abelian/1_equations.md#10_abelian/1_equations::prop::equation) a trivial kernel action uses affine transport in a restricted top. The independent copies use the top table of [copies](../10_abelian/1_equations.md#10_abelian/1_equations::lem::copies). Nonprincipal equations use affine transport on one local stabilizer image by [nonprincipal](../10_abelian/1_equations.md#10_abelian/1_equations::prop::nonprincipal). Principal equations give [principal](../10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::prop::principal), followed by [split](../10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::prop::split). In its cyclic case use relative vector transport in the terminal top itself.

   The preliminary procedures of [direct](../10_abelian/3_preliminary.md#10_abelian/3_preliminary::lem::direct) and [aggregate](../10_abelian/3_preliminary.md#10_abelian/3_preliminary::lem::aggregate) use top and local intersections. In the aggregate case one local image contains the action on all $br$ simple positions of the split, where $r$ is the number per summand. Here $br\le u\le M_0$ by the dimension argument for a split. A direct task uses the log order of one kernel factor instead. The original coupled subgroups remain the input cosets, even when the ambient action has been enlarged. The preliminary children and the doubled quotient comparisons belong to the structural tree already counted in [data](#11_bounds/2_reduction::lem::data).

4. **Substitution.** In these procedures submit every direct intersection on an available product as it stands, with $q=1$ and $Z=1$. For table and vector computations substitute [tables](../4_tables/4_match.md#4_tables/4_match::thm::tables) and [vector](../7_vectors/6_affine.md#7_vectors/6_affine::thm::vector). The result is an external request of exactly the displayed shape in [pass](#11_bounds/2_reduction::def::pass), by lifting sections before taking the wreath product. There is a single wreath operation per request. All top intersections use the request convention of [top](../9_structure/1_matching.md#9_structure/1_matching::lem::top).

5. **Number and size of calls.** Store the immediate generator images on the current domains. Recompute images of new generators by membership programs, keeping consecutive quotient maps separately. This avoids repeated expansion of words through an entire history.

   - **Propagation.** For [propagate](../9_structure/1_matching.md#9_structure/1_matching::lem::propagate) count component pairs, root images, radii, row pairs and pairs of proposals with their images. With $k$ rows a proposal carries either $(\sigma,i,P_0,j)$ for a side, starting row, incident part and endpoint, or $(\mathrm{old},j)$ for a previously assigned value. There are at most $2k^2+k$ proposal indices, since each row has only one incident part per side.

   Taking pairs and their prescribed images uses at most $(2k^2+k)^4$ combinations before any consistency test. The side labels remain distinct even if the two partitions agree. Every nonfinal propagation round reaches a new row, so $k+1$ rounds suffice. Root choices are choices of row images. The unknown local map is kept in the intersection group.
   - **Alignment.** For [one](../9_structure/3_alignment.md#9_structure/3_alignment::lem::one) count classes, root images, row pairs and lifts. Each strict round in [align](../9_structure/3_alignment.md#9_structure/3_alignment::prop::align) or [stabilize](../9_structure/4_common.md#9_structure/4_common::lem::stabilize) at least halves one group order. The sum of squared degrees bounds the number of such rounds. These are degrees on the compact row domains including the top. The rows of the projected and expanded tables come from orbits of factors or restrictions of their natural letters. Their counts are polynomial in the mass and those degrees.
   - **Abelian layers.** At an abelian step count elementary layers, composition factors, supporter comparisons, types, blocks and their images. Both loops of [cyclic](../10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::lem::cyclic) have at most the squared degree many strict changes. The candidate search of [heavy](../10_abelian/3_preliminary.md#10_abelian/3_preliminary::thm::heavy) uses at most this many nonabelian minimal normal subgroups, since distinct ones form a direct product.
   - **Equations and returns.** By [transitions](1_tasks.md#11_bounds/1_tasks::lem::transitions) the sum of the positive simple equation charges is at most $2048$ times the current mass. Each costs at most the square of the dimension in comparisons of summands, including comparisons of factor orbits in [nonprincipal](../10_abelian/1_equations.md#10_abelian/1_equations::prop::nonprincipal). Use the dimension also for the associated row counts. A direct preliminary step uses the same row loops as above. In the aggregate case the joint comparison uses a single group on the indicated positions. Each zero-kernel or terminal job is a return within these loops or the single root job.

   These are a fixed number of nested scans per task. By [data](#11_bounds/2_reduction::lem::data) every index set just counted has $b_0^{O(1)}$ elements. When constructing a table count all entries separately and one table call for their simultaneous match. In particular a scan of a list of automorphisms supplies local maps only. It does not index calls. Since the number of tasks is polynomial in $b_0$, there are $b_0^{O(1)}$ direct, table or relative vector calls before expanding the services. The heights, prices and local preparations use $(\mathfrak q_d b_0)^{O(1)}$ total work by [compute](../8_height/3_closure.md#8_height/3_closure::thm::compute) and [basic](../2_groups/3_services.md#2_groups/3_services::lem::basic).

   By [origin](#11_bounds/2_reduction::prop::origin) and [vector](../7_vectors/6_affine.md#7_vectors/6_affine::thm::vector) each vector call in dimension $u$ gives $(d+u+2)^{O(1)}$ short requests. A table on $k$ rows gives $(d+k+2)^{O(1)}$ by [tables](../4_tables/4_match.md#4_tables/4_match::thm::tables). In both cases the count is polynomial in $b_0$ and each record has $(\mathfrak q_d b_0)^{O(1)}$ bits. The number of substitutions is fixed. Use [substitution](../1_model/2_machine.md#1_model/2_machine::lem::substitution) and [rates](../2_groups/3_services.md#2_groups/3_services::lem::rates). The extra factors polynomial in $\mathfrak q_d$ enter the local time, absorbed by $2^{O(\mathsf F(d))}$. Multiplying just the count bounds proves the assertion for the external requests. $\blacksquare$
