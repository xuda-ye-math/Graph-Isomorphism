# Graph Isomorphism at Bounded Maximum Degree is FPT

**Xuda Ye, Deming Chu and Guang Lin**

This research manuscript gives a [deterministic algorithm](11_graph/1_main.md#11_graph/1_main::thm::main) for deciding isomorphism of two simple undirected graphs on $n\ge1$ vertices with maximum degree at most $d$. On a positive instance it constructs an isomorphism. Its bit complexity is

$$
                   T(n,d)\le 2^{O(d)}\,n^{O(1)}.
$$

The constants are absolute. The same algorithm works for disconnected graphs and for unequal vertex degrees. It runs in [polynomial time](11_graph/1_main.md#11_graph/1_main::cor::window) whenever $d=O(\log(n+2))$. These are mathematical claims of the manuscript. Formal verification of the graph bound is a separate project.

[Paper (PDF)](../Paper/main.pdf) · [Interactive dependency graph](dependencies.html) · [Reading order](#reading-order) · [File overview](#file-overview) · [Sources](references.md)

## How to check the bound

1. **Graph reduction.** The [flag construction](11_graph/1_main.md#11_graph/1_main::thm::flags) uses at most $12n^2$ string stabilizations. It retains full cosets so that a successful component comparison produces a vertex map. Apply the [quotient and table algorithm](10_bounds/4_intersection.md#10_bounds/4_intersection::cor::quotient).
2. **Uniform polynomial exponent.** The [faithful recurrence](10_bounds/4_intersection.md#10_bounds/4_intersection::thm::faithful) reduces degree $s$ to at most $s^{3/4}$ outside the terminal range. The [one-pass bound](10_bounds/2_reduction.md#10_bounds/2_reduction::prop::pass) separates local work from the number and size of recursive requests. Check the [task count](10_bounds/1_tasks.md#10_bounds/1_tasks::lem::count), [record sizes](10_bounds/2_reduction.md#10_bounds/2_reduction::lem::data) and [height theorem](7_height/3_closure.md#7_height/3_closure::thm::height) for these estimates.
3. **Dependence on the degree.** Trace vector requests to their [permutation sources](10_bounds/2_reduction.md#10_bounds/2_reduction::prop::origin). The [active-factor bound](6_vectors/4_sources.md#6_vectors/4_sources::thm::cost) and [two levels of tables](6_vectors/5_entries.md#6_vectors/5_entries::prop::mixed) use [auxiliary transport](5_auxiliary/18_algorithm.md#5_auxiliary/18_algorithm::thm::auxiliary) on $O(d)$ letters. This is where a factorial search would lose the linear exponent.
4. **Auxiliary recursion.** Start with the [restriction contract](5_auxiliary/17_recursion.md#5_auxiliary/17_recursion::def::contract) and its [counting proof](5_auxiliary/17_recursion.md#5_auxiliary/17_recursion::lem::count). The [normalized procedure](5_auxiliary/16_restriction.md#5_auxiliary/16_restriction::thm::restrict) meets this contract. Two key checks are [reuse of the same forest](5_auxiliary/1_forest.md#5_auxiliary/1_forest::thm::forest) across subgroup changes and [synchronization](5_auxiliary/13_synchronization.md#5_auxiliary/13_synchronization::thm::sync) of all occurrences of a common endpoint. The latter retains the [simultaneous scalars](5_auxiliary/14_components.md#5_auxiliary/14_components::lem::endpoints) attached to words for the identity.

## Working through a proof

**Keep all choices until the final test.** Our actions are on the right. If a map $z$ takes $x$ to $y$, the set of all solutions is $H_xz$, where $H_x$ fixes $x$. A second test $u^g=v$ therefore asks for $h\in H_x$ with $u^h=v^{z^{-1}}$. A successful search returns the new subgroup and a representative, with $z$ restored on the right. For example, both maps from a rooted two-leaf star to a second such star match the center. The next test may require a particular leaf to go to a prescribed leaf. Discarding either choice at the center could lose the required map. See [groups and cosets](1_groups/1_presentations.md#1_groups/1_presentations::def::intersection) and the [layer invariant](11_graph/1_main.md#11_graph/1_main::thm::flags).

**Track the cost of a call separately from its answer.** The [parameter definitions](1_groups/3_services.md#1_groups/3_services::def::sizes) distinguish the explicit input length $N$, the maximum degree bound $d$ raised to at least five for group calculations, the auxiliary scale $P=2^{\lceil\log(d+2)\rceil^2}$ and the local cost scale $F_d=2^d$. All logarithms have base two unless indicated. A reduction may call a subroutine whose time bound is proved later. Check its contract by counting requests, bounding the length of each request and charging the remaining work separately.

**Distinguish the two recursions.** In [5·17](5_auxiliary/17_recursion.md#5_auxiliary/17_recursion::thm::recursion) the aim is single exponential cost in the number of faithful letters. This algorithm is used locally. In [10·4](10_bounds/4_intersection.md#10_bounds/4_intersection::thm::faithful) the faithful degree can be large compared with $d$. Only the smaller request count multiplies the recursive time. At a nonterminal node the condition $P<s+2$ absorbs that count into an absolute power of $s+2$. Along a branch the logarithms of the remaining degrees have a geometric sum.

**Trace an external input.** For example, [solvable transport](2_algebra/2_solvable.md#2_algebra/2_solvable::thm::solvable_cost) uses a fixed group class. At the [call site](4_positions/3_batches.md#4_positions/3_batches::prop::exact) identify the solvable group acting in that subroutine and check where the field characteristic is charged. In [6·2](6_vectors/2_alternating.md#6_vectors/2_alternating::prop::short) the first proof uses disjoint blocks of five letters. The [second proof](6_vectors/2_alternating.md#6_vectors/2_alternating::lem::second_bound) uses the tabloid form and the dimension bounds in [KMT](references.md#references::ref::KMT). The first proof suffices for all subsequent modules.

## Reading order

The table gives a topological order. File IDs use the chapter number, a middle dot and the file number. For example, **1·2** opens [1_groups/2_sections](1_groups/2_sections.md) and **5·10** opens [5_auxiliary/10_paths](5_auxiliary/10_paths.md). **R** denotes the unnumbered bibliography.

- **1·1–1·4, 2·1–2·2, 3·1–3·2** give the group, algebra and table operations.
- **4·1–4·4** control positions, lift separation and agreement on regular fibers.
- **5·1–5·5** normalize the permutation domain and encode projective and semilinear actions. **5·6–5·10** reduce to common algebras and compare operators and paths. **5·11–5·14** combine the conditions at shared endpoints. **5·15–5·18** lift through the radical, count the recursion and obtain subspace transport.
- **6·1–6·6** use the auxiliary result for vector and affine problems. **7·1–7·3** prove the separate height estimates.
- **8·1–8·4, 9·1–9·3** build the structural reduction, including the abelian layers.
- **10·1–10·4, 11·1** establish the costs and return to graph isomorphism.

## File overview

| ID | File | Role | Key tags |
|:--|:--|:--|:--|
| R | [references](references.md) | Bibliographic keys and the locations of external results. | [`ref::LM`](references.md#references::ref::LM), [`ref::KL`](references.md#references::ref::KL), [`ref::GMP`](references.md#references::ref::GMP) |
| 1·1 | [1_groups/1_presentations](1_groups/1_presentations.md) | Present quotients and lift entire cosets through projections. | [`def::graph_time`](1_groups/1_presentations.md#1_groups/1_presentations::def::graph_time), [`def::table`](1_groups/1_presentations.md#1_groups/1_presentations::def::table), [`lem::cosets`](1_groups/1_presentations.md#1_groups/1_presentations::lem::cosets) |
| 1·2 | [1_groups/2_sections](1_groups/2_sections.md) | Control linked simple factors and small sets of point tests. | [`lem::diagonals`](1_groups/2_sections.md#1_groups/2_sections::lem::diagonals), [`thm::short_points`](1_groups/2_sections.md#1_groups/2_sections::thm::short_points), [`lem::primitive`](1_groups/2_sections.md#1_groups/2_sections::lem::primitive), [`thm::cubic`](1_groups/2_sections.md#1_groups/2_sections::thm::cubic) |
| 1·3 | [1_groups/3_services](1_groups/3_services.md) | Separate the cost of group operations from that of a short wreath-product intersection. | [`def::sizes`](1_groups/3_services.md#1_groups/3_services::def::sizes), [`lem::basic`](1_groups/3_services.md#1_groups/3_services::lem::basic), [`def::wreath`](1_groups/3_services.md#1_groups/3_services::def::wreath) |
| 1·4 | [1_groups/4_mass](1_groups/4_mass.md) | Bound the total number of strict subgroup changes on a fixed letter set. | [`def::mass`](1_groups/4_mass.md#1_groups/4_mass::def::mass), [`lem::size`](1_groups/4_mass.md#1_groups/4_mass::lem::size) |
| 2·1 | [2_algebra/1_fields](2_algebra/1_fields.md) | Compute over finite fields, split algebras and produce module isomorphisms. | [`lem::radical`](2_algebra/1_fields.md#2_algebra/1_fields::lem::radical), [`lem::module_isomorphism`](2_algebra/1_fields.md#2_algebra/1_fields::lem::module_isomorphism), [`thm::field_cost`](2_algebra/1_fields.md#2_algebra/1_fields::thm::field_cost) |
| 2·2 | [2_algebra/2_solvable](2_algebra/2_solvable.md) | Correct scalars and finish transport in an explicit solvable group. | [`lem::scalar_preimage`](2_algebra/2_solvable.md#2_algebra/2_solvable::lem::scalar_preimage), [`thm::solvable_cost`](2_algebra/2_solvable.md#2_algebra/2_solvable::thm::solvable_cost) |
| 3·1 | [3_tables/1_labels](3_tables/1_labels.md) | Match restrictions of cosets by grouping and splitting rows. | [`lem::split`](3_tables/1_labels.md#3_tables/1_labels::lem::split), [`thm::sparse`](3_tables/1_labels.md#3_tables/1_labels::thm::sparse), [`cor::orbit`](3_tables/1_labels.md#3_tables/1_labels::cor::orbit), [`lem::subsets`](3_tables/1_labels.md#3_tables/1_labels::lem::subsets) |
| 3·2 | [3_tables/2_wreath](3_tables/2_wreath.md) | Reduce one explicit table to short requests over its original group. | [`lem::fixed`](3_tables/2_wreath.md#3_tables/2_wreath::lem::fixed), [`lem::active`](3_tables/2_wreath.md#3_tables/2_wreath::lem::active), [`thm::tables`](3_tables/2_wreath.md#3_tables/2_wreath::thm::tables) |
| 4·1 | [4_positions/1_support](4_positions/1_support.md) | Bound the nonabelian factors left after removing small perfect subgroups. | [`def::slots`](4_positions/1_support.md#4_positions/1_support::def::slots), [`lem::five`](4_positions/1_support.md#4_positions/1_support::lem::five), [`lem::selection`](4_positions/1_support.md#4_positions/1_support::lem::selection), [`lem::residual`](4_positions/1_support.md#4_positions/1_support::lem::residual) |
| 4·2 | [4_positions/2_lifts](4_positions/2_lifts.md) | Separate matrix lifts up to units of an algebra, including its radical. | [`lem::units`](4_positions/2_lifts.md#4_positions/2_lifts::lem::units), [`lem::unit_test`](4_positions/2_lifts.md#4_positions/2_lifts::lem::unit_test), [`thm::separate`](4_positions/2_lifts.md#4_positions/2_lifts::thm::separate) |
| 4·3 | [4_positions/3_batches](4_positions/3_batches.md) | Align a cyclic span, reuse a child answer and restore exact transport. | [`def::mixed`](4_positions/3_batches.md#4_positions/3_batches::def::mixed), [`lem::entry_coset`](4_positions/3_batches.md#4_positions/3_batches::lem::entry_coset), [`prop::exact`](4_positions/3_batches.md#4_positions/3_batches::prop::exact) |
| 4·4 | [4_positions/4_ordinary](4_positions/4_ordinary.md) | Intersect position actions and bound the cost of local batches. | [`def::tasks`](4_positions/4_ordinary.md#4_positions/4_ordinary::def::tasks), [`lem::equalizer`](4_positions/4_ordinary.md#4_positions/4_ordinary::lem::equalizer), [`thm::local`](4_positions/4_ordinary.md#4_positions/4_ordinary::thm::local) |
| 5·1 | [5_auxiliary/1_forest](5_auxiliary/1_forest.md) | Bound the total index of all enumerated subgroup changes using one forest. | [`lem::narrow`](5_auxiliary/1_forest.md#5_auxiliary/1_forest::lem::narrow), [`thm::forest`](5_auxiliary/1_forest.md#5_auxiliary/1_forest::thm::forest), [`cor::short`](5_auxiliary/1_forest.md#5_auxiliary/1_forest::cor::short) |
| 5·2 | [5_auxiliary/2_tables](5_auxiliary/2_tables.md) | Solve additional permutation tables, test specified labels and lift algebra units. | [`lem::tables`](5_auxiliary/2_tables.md#5_auxiliary/2_tables::lem::tables), [`def::pair`](5_auxiliary/2_tables.md#5_auxiliary/2_tables::def::pair), [`lem::specified`](5_auxiliary/2_tables.md#5_auxiliary/2_tables::lem::specified), [`lem::lift`](5_auxiliary/2_tables.md#5_auxiliary/2_tables::lem::lift) |
| 5·3 | [5_auxiliary/3_representations](5_auxiliary/3_representations.md) | Distinguish subgroup orbits and realize labels as distinct lines. | [`thm::universal`](5_auxiliary/3_representations.md#5_auxiliary/3_representations::thm::universal), [`cor::labels`](5_auxiliary/3_representations.md#5_auxiliary/3_representations::cor::labels) |
| 5·4 | [5_auxiliary/4_characters](5_auxiliary/4_characters.md) | Induce a small representation with a chosen central character. | [`lem::decomposition`](5_auxiliary/4_characters.md#5_auxiliary/4_characters::lem::decomposition), [`lem::alternating`](5_auxiliary/4_characters.md#5_auxiliary/4_characters::lem::alternating), [`thm::small`](5_auxiliary/4_characters.md#5_auxiliary/4_characters::thm::small) |
| 5·5 | [5_auxiliary/5_encoding](5_auxiliary/5_encoding.md) | Enforce semilinear tensor motions by a common operator domain. | [`def::motion`](5_auxiliary/5_encoding.md#5_auxiliary/5_encoding::def::motion), [`lem::paths`](5_auxiliary/5_encoding.md#5_auxiliary/5_encoding::lem::paths), [`thm::encode`](5_auxiliary/5_encoding.md#5_auxiliary/5_encoding::thm::encode) |
| 5·6 | [5_auxiliary/6_projections](5_auxiliary/6_projections.md) | Maintain both projection conditions inside one algebra with opposite multiplication on the second side. | [`lem::project`](5_auxiliary/6_projections.md#5_auxiliary/6_projections::lem::project), [`lem::cut`](5_auxiliary/6_projections.md#5_auxiliary/6_projections::lem::cut), [`thm::projection`](5_auxiliary/6_projections.md#5_auxiliary/6_projections::thm::projection) |
| 5·7 | [5_auxiliary/7_descent](5_auxiliary/7_descent.md) | Choose a strict split and reduce scalar defects to signs at fixed components. | [`thm::descent`](5_auxiliary/7_descent.md#5_auxiliary/7_descent::thm::descent), [`lem::signs`](5_auxiliary/7_descent.md#5_auxiliary/7_descent::lem::signs), [`thm::rectangle`](5_auxiliary/7_descent.md#5_auxiliary/7_descent::thm::rectangle) |
| 5·8 | [5_auxiliary/8_prescriptions](5_auxiliary/8_prescriptions.md) | Find a small invariant space and force a shared change of basis. | [`lem::escape`](5_auxiliary/8_prescriptions.md#5_auxiliary/8_prescriptions::lem::escape), [`thm::anchor`](5_auxiliary/8_prescriptions.md#5_auxiliary/8_prescriptions::thm::anchor), [`cor::operators`](5_auxiliary/8_prescriptions.md#5_auxiliary/8_prescriptions::cor::operators) |
| 5·9 | [5_auxiliary/9_centers](5_auxiliary/9_centers.md) | Test operator assignments while preserving field motion on the centers. | [`def::centers`](5_auxiliary/9_centers.md#5_auxiliary/9_centers::def::centers), [`thm::moving`](5_auxiliary/9_centers.md#5_auxiliary/9_centers::thm::moving) |
| 5·10 | [5_auxiliary/10_paths](5_auxiliary/10_paths.md) | Check the scalar consistency of paths and isolate the first nonproportional family. | [`lem::edge`](5_auxiliary/10_paths.md#5_auxiliary/10_paths::lem::edge), [`lem::scalar`](5_auxiliary/10_paths.md#5_auxiliary/10_paths::lem::scalar), [`thm::paths`](5_auxiliary/10_paths.md#5_auxiliary/10_paths::thm::paths) |
| 5·11 | [5_auxiliary/11_batches](5_auxiliary/11_batches.md) | Cover a transitive set and compare necessary arrows over each parent. | [`def::cosets`](5_auxiliary/11_batches.md#5_auxiliary/11_batches::def::cosets), [`lem::cover`](5_auxiliary/11_batches.md#5_auxiliary/11_batches::lem::cover), [`lem::convert`](5_auxiliary/11_batches.md#5_auxiliary/11_batches::lem::convert), [`lem::batch`](5_auxiliary/11_batches.md#5_auxiliary/11_batches::lem::batch) |
| 5·12 | [5_auxiliary/12_subfields](5_auxiliary/12_subfields.md) | Use Frobenius ratios to remove common word ambiguities. | [`lem::form`](5_auxiliary/12_subfields.md#5_auxiliary/12_subfields::lem::form), [`lem::ratios`](5_auxiliary/12_subfields.md#5_auxiliary/12_subfields::lem::ratios), [`thm::subfields`](5_auxiliary/12_subfields.md#5_auxiliary/12_subfields::thm::subfields) |
| 5·13 | [5_auxiliary/13_synchronization](5_auxiliary/13_synchronization.md) | Enforce simultaneous center conditions by decreasing the dimension or the degree. | [`lem::tree`](5_auxiliary/13_synchronization.md#5_auxiliary/13_synchronization::lem::tree), [`lem::large`](5_auxiliary/13_synchronization.md#5_auxiliary/13_synchronization::lem::large), [`lem::pencils`](5_auxiliary/13_synchronization.md#5_auxiliary/13_synchronization::lem::pencils), [`thm::sync`](5_auxiliary/13_synchronization.md#5_auxiliary/13_synchronization::thm::sync) |
| 5·14 | [5_auxiliary/14_components](5_auxiliary/14_components.md) | Charge only the invariant subspace and transfer the returned conditions to physical pairs. | [`def::requests`](5_auxiliary/14_components.md#5_auxiliary/14_components::def::requests), [`lem::proper`](5_auxiliary/14_components.md#5_auxiliary/14_components::lem::proper), [`lem::return`](5_auxiliary/14_components.md#5_auxiliary/14_components::lem::return), [`thm::component`](5_auxiliary/14_components.md#5_auxiliary/14_components::thm::component) |
| 5·15 | [5_auxiliary/15_layers](5_auxiliary/15_layers.md) | Lift through one quotient with two residual embeddings and a common unit. | [`lem::quotient`](5_auxiliary/15_layers.md#5_auxiliary/15_layers::lem::quotient), [`lem::realize`](5_auxiliary/15_layers.md#5_auxiliary/15_layers::lem::realize), [`thm::layer`](5_auxiliary/15_layers.md#5_auxiliary/15_layers::thm::layer) |
| 5·16 | [5_auxiliary/16_restriction](5_auxiliary/16_restriction.md) | Use the residue test and the layer tests until the first necessary cut. | [`lem::residue`](5_auxiliary/16_restriction.md#5_auxiliary/16_restriction::lem::residue), [`thm::restrict`](5_auxiliary/16_restriction.md#5_auxiliary/16_restriction::thm::restrict) |
| 5·17 | [5_auxiliary/17_recursion](5_auxiliary/17_recursion.md) | Count exact requests, normalization splits and proper continuations together. | [`def::contract`](5_auxiliary/17_recursion.md#5_auxiliary/17_recursion::def::contract), [`lem::count`](5_auxiliary/17_recursion.md#5_auxiliary/17_recursion::lem::count), [`thm::recursion`](5_auxiliary/17_recursion.md#5_auxiliary/17_recursion::thm::recursion) |
| 5·18 | [5_auxiliary/18_algorithm](5_auxiliary/18_algorithm.md) | Compute all vector and subspace transporters on permutation sections. | [`thm::vectors`](5_auxiliary/18_algorithm.md#5_auxiliary/18_algorithm::thm::vectors), [`thm::auxiliary`](5_auxiliary/18_algorithm.md#5_auxiliary/18_algorithm::thm::auxiliary), [`cor::ordinary`](5_auxiliary/18_algorithm.md#5_auxiliary/18_algorithm::cor::ordinary) |
| 6·1 | [6_vectors/1_slots](6_vectors/1_slots.md) | Split centers and turn elementary chief factors into lines on a fourth tensor power. | [`lem::chief_split`](6_vectors/1_slots.md#6_vectors/1_slots::lem::chief_split), [`prop::simple_slots`](6_vectors/1_slots.md#6_vectors/1_slots::prop::simple_slots), [`lem::isotropic_plane`](6_vectors/1_slots.md#6_vectors/1_slots::lem::isotropic_plane) |
| 6·2 | [6_vectors/2_alternating](6_vectors/2_alternating.md) | Use disjoint five-letter blocks to find a dual line and a family of small quotients. Check the estimate independently by linearization. | [`prop::short`](6_vectors/2_alternating.md#6_vectors/2_alternating::prop::short), [`cor::quotients`](6_vectors/2_alternating.md#6_vectors/2_alternating::cor::quotients), [`lem::second_bound`](6_vectors/2_alternating.md#6_vectors/2_alternating::lem::second_bound) |
| 6·3 | [6_vectors/3_coordinates](6_vectors/3_coordinates.md) | Compress the large alternating slots and retain the scalar information. | [`lem::labels`](6_vectors/3_coordinates.md#6_vectors/3_coordinates::lem::labels), [`prop::reduce`](6_vectors/3_coordinates.md#6_vectors/3_coordinates::prop::reduce), [`lem::coordinate`](6_vectors/3_coordinates.md#6_vectors/3_coordinates::lem::coordinate) |
| 6·4 | [6_vectors/4_sources](6_vectors/4_sources.md) | Bound the active factors through two orbits of a permutation source. | [`def::source`](6_vectors/4_sources.md#6_vectors/4_sources::def::source), [`lem::two`](6_vectors/4_sources.md#6_vectors/4_sources::lem::two), [`thm::cost`](6_vectors/4_sources.md#6_vectors/4_sources::thm::cost) |
| 6·5 | [6_vectors/5_entries](6_vectors/5_entries.md) | Use the auxiliary algorithm for the span at a batch and solve the inner support table. | [`lem::supports`](6_vectors/5_entries.md#6_vectors/5_entries::lem::supports), [`prop::mixed`](6_vectors/5_entries.md#6_vectors/5_entries::prop::mixed), [`prop::leaf`](6_vectors/5_entries.md#6_vectors/5_entries::prop::leaf), [`lem::choose`](6_vectors/5_entries.md#6_vectors/5_entries::lem::choose) |
| 6·6 | [6_vectors/6_affine](6_vectors/6_affine.md) | Separate external requests from internal vector work. | [`lem::unique_minimal`](6_vectors/6_affine.md#6_vectors/6_affine::lem::unique_minimal), [`lem::local_affine`](6_vectors/6_affine.md#6_vectors/6_affine::lem::local_affine), [`thm::vector`](6_vectors/6_affine.md#6_vectors/6_affine::thm::vector) |
| 7·1 | [7_height/1_prices](7_height/1_prices.md) | Price each simple type and define a height witness. | [`def::price`](7_height/1_prices.md#7_height/1_prices::def::price), [`lem::crossing`](7_height/1_prices.md#7_height/1_prices::lem::crossing), [`def::height_data`](7_height/1_prices.md#7_height/1_prices::def::height_data) |
| 7·2 | [7_height/2_linear](7_height/2_linear.md) | Prove height bounds below the current induction level. | [`thm::linear_height`](7_height/2_linear.md#7_height/2_linear::thm::linear_height), [`lem::proper_alt`](7_height/2_linear.md#7_height/2_linear::lem::proper_alt) |
| 7·3 | [7_height/3_closure](7_height/3_closure.md) | Prove section closure and compute characteristic witnesses. | [`lem::sections`](7_height/3_closure.md#7_height/3_closure::lem::sections), [`thm::height`](7_height/3_closure.md#7_height/3_closure::thm::height), [`thm::compute`](7_height/3_closure.md#7_height/3_closure::thm::compute) |
| 8·1 | [8_structure/1_matching](8_structure/1_matching.md) | Retain both sets of row constraints and propagate each proposed root map through a whole component. | [`def::ordinary`](8_structure/1_matching.md#8_structure/1_matching::def::ordinary), [`lem::propagate`](8_structure/1_matching.md#8_structure/1_matching::lem::propagate), [`thm::diagonal`](8_structure/1_matching.md#8_structure/1_matching::thm::diagonal) |
| 8·2 | [8_structure/2_layers](8_structure/2_layers.md) | Match the first nonabelian rows and restore their correlations. | [`def::schedule`](8_structure/2_layers.md#8_structure/2_layers::def::schedule), [`prop::layer`](8_structure/2_layers.md#8_structure/2_layers::prop::layer), [`prop::first`](8_structure/2_layers.md#8_structure/2_layers::prop::first) |
| 8·3 | [8_structure/3_alignment](8_structure/3_alignment.md) | Align the two projections while retaining their original links. | [`lem::alternative`](8_structure/3_alignment.md#8_structure/3_alignment::lem::alternative), [`prop::expand`](8_structure/3_alignment.md#8_structure/3_alignment::prop::expand), [`prop::align`](8_structure/3_alignment.md#8_structure/3_alignment::prop::align) |
| 8·4 | [8_structure/4_common](8_structure/4_common.md) | Pass the distinguished action across links and recover the intersection. | [`prop::propagation`](8_structure/4_common.md#8_structure/4_common::prop::propagation), [`lem::pure`](8_structure/4_common.md#8_structure/4_common::lem::pure), [`thm::second`](8_structure/4_common.md#8_structure/4_common::thm::second) |
| 9·1 | [9_abelian/1_equations](9_abelian/1_equations.md) | Write the elementary discrepancy as a cocycle and find the parent of a nonprincipal equation. | [`lem::copies`](9_abelian/1_equations.md#9_abelian/1_equations::lem::copies), [`prop::equation`](9_abelian/1_equations.md#9_abelian/1_equations::prop::equation), [`prop::nonprincipal`](9_abelian/1_equations.md#9_abelian/1_equations::prop::nonprincipal) |
| 9·2 | [9_abelian/2_homogeneous](9_abelian/2_homogeneous.md) | Count the supporters of a simple type and split the vector task. | [`lem::support`](9_abelian/2_homogeneous.md#9_abelian/2_homogeneous::lem::support), [`lem::cyclic`](9_abelian/2_homogeneous.md#9_abelian/2_homogeneous::lem::cyclic), [`prop::split`](9_abelian/2_homogeneous.md#9_abelian/2_homogeneous::prop::split) |
| 9·3 | [9_abelian/3_preliminary](9_abelian/3_preliminary.md) | Isolate a large characteristic factor and restore coupled coordinates. | [`thm::heavy`](9_abelian/3_preliminary.md#9_abelian/3_preliminary::thm::heavy), [`lem::aggregate`](9_abelian/3_preliminary.md#9_abelian/3_preliminary::lem::aggregate), [`cor::charges`](9_abelian/3_preliminary.md#9_abelian/3_preliminary::cor::charges) |
| 10·1 | [10_bounds/1_tasks](10_bounds/1_tasks.md) | Bound structural depth and branching, and construct the permutation covers. | [`lem::path`](10_bounds/1_tasks.md#10_bounds/1_tasks::lem::path), [`lem::count`](10_bounds/1_tasks.md#10_bounds/1_tasks::lem::count), [`lem::covers`](10_bounds/1_tasks.md#10_bounds/1_tasks::lem::covers) |
| 10·2 | [10_bounds/2_reduction](10_bounds/2_reduction.md) | Bound current tops, trace every source and count the calls leaving a reduction. | [`lem::data`](10_bounds/2_reduction.md#10_bounds/2_reduction::lem::data), [`prop::origin`](10_bounds/2_reduction.md#10_bounds/2_reduction::prop::origin), [`prop::pass`](10_bounds/2_reduction.md#10_bounds/2_reduction::prop::pass) |
| 10·3 | [10_bounds/3_small](10_bounds/3_small.md) | Solve the small-order cases and cyclic extensions without the faithful recurrence. | [`lem::irreducible`](10_bounds/3_small.md#10_bounds/3_small::lem::irreducible), [`thm::small`](10_bounds/3_small.md#10_bounds/3_small::thm::small) |
| 10·4 | [10_bounds/4_intersection](10_bounds/4_intersection.md) | Convert log order to faithful degree and prove the polynomial bound on the recursion tree. | [`lem::trivial`](10_bounds/4_intersection.md#10_bounds/4_intersection::lem::trivial), [`thm::faithful`](10_bounds/4_intersection.md#10_bounds/4_intersection::thm::faithful), [`cor::quotient`](10_bounds/4_intersection.md#10_bounds/4_intersection::cor::quotient) |
| 11·1 | [11_graph/1_main](11_graph/1_main.md) | Use incidence flags and the complete stabilizer to construct a vertex bijection. | [`thm::flags`](11_graph/1_main.md#11_graph/1_main::thm::flags), [`thm::main`](11_graph/1_main.md#11_graph/1_main::thm::main), [`cor::window`](11_graph/1_main.md#11_graph/1_main::cor::window) |

## Dependencies

Read the graph from bottom to top. An arrow $A\to B$ means that $B$ uses $A$. The static diagram retains the same reachability with the fewest arrows. When a path through other files already connects $A$ to $B$, the diagram omits the direct arrow.

Open the [interactive dependency graph](dependencies.html) locally to see all direct imports and citations, look up a file or statement, and follow links in either direction. Search by file ID (for example, `5·3`), statement number (`Lemma 7.2`) or printed page (`p. 50`). Each entry links to its location in the paper. The main theorem has separate links to its statement and proof. Keep the two directories together when moving the files.

File links are extracted from the declared imports and citations. Statement links are the explicit definition links and other cross-references in the text. They include background sources and the optional second proof. The graph records how the manuscript is written. Its edges alone do not establish mathematical sufficiency.

```mermaid
flowchart BT
    m11_1["11·1  Graph isomorphism"]
    m10_4["10·4  Faithful descent"]
    m10_3["10·3  Small quotients"]
    m10_2["10·2  One reduction"]
    m10_1["10·1  Tasks and covers"]
    m9_3["9·3  Preliminary tasks"]
    m9_2["9·2  Homogeneous tasks"]
    m9_1["9·1  Affine equations"]
    m8_4["8·4  Pure diagonals"]
    m8_3["8·3  Main supports"]
    m8_2["8·2  First projections"]
    m8_1["8·1  Linked rows"]
    m7_3["7·3  Characteristic layers"]
    m7_2["7·2  Proper projections"]
    m7_1["7·1  Prices and height"]
    m6_6["6·6  Affine transport"]
    m6_5["6·5  Two tables"]
    m6_4["6·4  Permutation sources"]
    m6_3["6·3  Genuine coordinates"]
    m6_2["6·2  Alternating modules"]
    m6_1["6·1  Tensor coordinates"]
    m5_18["5·18  Auxiliary transport"]
    m5_17["5·17  Recursion cost"]
    m5_16["5·16  Normalized restriction"]
    m5_15["5·15  Radical layers"]
    m5_14["5·14  Component comparison"]
    m5_13["5·13  Synchronization"]
    m5_12["5·12  Subfield forms"]
    m5_11["5·11  Indexed batches"]
    m5_10["5·10  Path comparisons"]
    m5_9["5·9  Moving centers"]
    m5_8["5·8  Identity coordinate"]
    m5_7["5·7  Strict descent"]
    m5_6["5·6  Common algebra"]
    m5_5["5·5  Moving blocks"]
    m5_4["5·4  Prescribed scalars"]
    m5_3["5·3  Label vectors"]
    m5_2["5·2  Tables and unit tests"]
    m5_1["5·1  Repeated normalization"]
    m4_4["4·4  Position agreement"]
    m4_3["4·3  Batch tables"]
    m4_2["4·2  Lift separation"]
    m4_1["4·1  Small supports"]
    m3_2["3·2  Table matching"]
    m3_1["3·1  Sparse labels"]
    m2_2["2·2  Solvable transport"]
    m2_1["2·1  Finite algebras"]
    m1_4["1·4  Subgroup chains"]
    m1_3["1·3  Short requests"]
    m1_2["1·2  Simple sections"]
    m1_1["1·1  Groups and cosets"]
    R["R  References"]
    m10_4 --> m11_1
    m10_3 --> m10_4
    m10_2 --> m10_4
    m9_2 --> m10_3
    m10_1 --> m10_2
    m9_3 --> m10_1
    m9_2 --> m9_3
    m8_4 --> m9_3
    m9_1 --> m9_2
    m8_2 --> m9_1
    m8_3 --> m8_4
    m8_2 --> m8_3
    m8_1 --> m8_2
    m7_3 --> m8_2
    m6_6 --> m8_1
    m7_2 --> m7_3
    m7_1 --> m7_2
    m6_4 --> m7_1
    m1_4 --> m7_1
    m6_5 --> m6_6
    m6_4 --> m6_5
    m5_18 --> m6_5
    m6_3 --> m6_4
    m6_2 --> m6_3
    m6_1 --> m6_3
    m4_3 --> m6_2
    m3_2 --> m6_1
    m2_1 --> m6_1
    m5_17 --> m5_18
    m5_16 --> m5_18
    m5_2 --> m5_17
    m5_1 --> m5_17
    m1_4 --> m5_17
    m5_15 --> m5_16
    m5_14 --> m5_15
    m5_13 --> m5_14
    m5_10 --> m5_14
    m5_12 --> m5_13
    m5_9 --> m5_13
    m5_11 --> m5_12
    m5_8 --> m5_11
    m5_7 --> m5_10
    m5_8 --> m5_9
    m5_7 --> m5_8
    m5_6 --> m5_7
    m5_5 --> m5_7
    m5_2 --> m5_6
    m5_4 --> m5_5
    m5_3 --> m5_5
    m5_2 --> m5_4
    m5_1 --> m5_4
    m2_1 --> m5_3
    m1_2 --> m5_3
    m4_4 --> m5_2
    m1_2 --> m5_1
    m4_3 --> m4_4
    m4_2 --> m4_3
    m3_1 --> m4_3
    m2_2 --> m4_3
    m4_1 --> m4_2
    m2_1 --> m4_2
    m1_2 --> m4_1
    m3_1 --> m3_2
    m1_3 --> m3_2
    m1_1 --> m3_1
    m2_1 --> m2_2
    m1_1 --> m2_2
    m1_2 --> m1_4
    m1_2 --> m1_3
    m1_1 --> m1_2
    R --> m1_1
```
