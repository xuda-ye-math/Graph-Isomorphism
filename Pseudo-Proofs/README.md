# Graph Isomorphism at Bounded Maximum Degree is FPT

**Xuda Ye, Deming Chu and Guang Lin**

A single deterministic algorithm decides isomorphism of two simple undirected graphs of order $n$ and maximum degree at most $d$. It returns a vertex bijection whenever one exists. For $n\ge1$ its bit complexity is
$$
                         T(n,d)\le 2^{O(d)}n^{O(1)}.
$$
The exponents are absolute. The [precise bound](12_graph/1_main.md#12_graph/1_main::thm::main) also covers order zero. The algorithm measures the degrees from the [input rows](1_model/1_target.md#1_model/1_target::def::words). It works for disconnected graphs and runs in polynomial time for $d=O(\log(n+2))$.

[Paper (PDF)](../Paper/main.pdf) · [Interactive proof](https://xuda-ye-math.github.io/Graph-Isomorphism/Pseudo-Proofs/dependencies.html) · [Offline HTML](dependencies.html) · [Paper guide](../Paper/README.md) · [Reading order](#reading-order) · [File overview](#file-overview) · [Sources](references.md)

## How to check the bound

1. **Graph reduction.** The [flag construction](12_graph/1_main.md#12_graph/1_main::thm::flags) uses at most $n^2$ string stabilizations. One [ordered-pair string](12_graph/1_main.md#12_graph/1_main::lem::extension) checks all incidences, colors and new edges at a layer. It retains full cosets so that a successful component comparison produces a vertex map. Apply the [quotient and table algorithm](11_bounds/4_intersection.md#11_bounds/4_intersection::cor::quotient).
2. **Uniform polynomial exponent.** The [faithful recurrence](11_bounds/4_intersection.md#11_bounds/4_intersection::thm::faithful) reduces degree $s$ to at most $s^{3/4}$ outside the terminal range. The [one-pass bound](11_bounds/2_reduction.md#11_bounds/2_reduction::prop::pass) separates local work from the number and size of recursive requests. Check the [task count](11_bounds/1_tasks.md#11_bounds/1_tasks::lem::count), [record sizes](11_bounds/2_reduction.md#11_bounds/2_reduction::lem::data) and [height theorem](8_height/3_closure.md#8_height/3_closure::thm::height) for these estimates.
3. **Dependence on the degree.** Trace vector requests to their [permutation sources](11_bounds/2_reduction.md#11_bounds/2_reduction::prop::origin). The [active-factor bound](7_vectors/4_sources.md#7_vectors/4_sources::thm::cost) and [two levels of tables](7_vectors/5_entries.md#7_vectors/5_entries::prop::mixed) use [single-subspace transport](6_auxiliary/18_algorithm.md#6_auxiliary/18_algorithm::lem::span) on $O(d)$ letters. This is where a factorial search would lose the linear exponent.
4. **Auxiliary recursion.** Start with the [restriction contract](6_auxiliary/17_recursion.md#6_auxiliary/17_recursion::def::contract) and its [counting proof](6_auxiliary/17_recursion.md#6_auxiliary/17_recursion::lem::count). The [normalized procedure](6_auxiliary/16_restriction.md#6_auxiliary/16_restriction::thm::restrict) meets this contract. Two key checks are [reuse of the same forest](6_auxiliary/1_forest.md#6_auxiliary/1_forest::thm::forest) across subgroup changes and [synchronization](6_auxiliary/13_synchronization.md#6_auxiliary/13_synchronization::thm::sync) of all occurrences of a common endpoint. The latter retains the [simultaneous scalars](6_auxiliary/14_components.md#6_auxiliary/14_components::lem::endpoints) attached to words for the identity.
5. **Height.** The [simple-group prices](8_height/1_prices.md#8_height/1_prices::def::price) use integer square roots for nonalternating groups and a [binary scale](8_height/1_prices.md#8_height/1_prices::lem::dyadic) for alternating groups. A [general height bound](8_height/2_linear.md#8_height/2_linear::lem::coarse) leaves a square-root remainder. When one simple factor accounts for almost all the log order, the [layers below that factor](8_height/2_linear.md#8_height/2_linear::lem::below) give the sharper estimate needed for [strict descent](8_height/2_linear.md#8_height/2_linear::lem::proper_nonalt).

## Working through a proof

**Keep all choices until the final test.** Our actions are on the right. If a map $z$ takes $x$ to $y$, the set of all solutions is $H_xz$, where $H_x$ fixes $x$. A second test $u^g=v$ therefore asks for $h\in H_x$ with $u^h=v^{z^{-1}}$. A successful search returns the new subgroup and a representative, with $z$ restored on the right. For example, both maps from a rooted two-leaf star to a second such star match the center. The next test may require a particular leaf to go to a prescribed leaf. Discarding either choice at the center could lose the required map. See [groups and cosets](2_groups/1_presentations.md#2_groups/1_presentations::def::intersection) and the [layer invariant](12_graph/1_main.md#12_graph/1_main::thm::flags).

**Track the cost of a call separately from its answer.** The [parameter definitions](2_groups/3_services.md#2_groups/3_services::def::sizes) distinguish the explicit input length $N$, the working bound $d$ for group calculations, the request scale $\mathfrak{q}_d=2^{r_d^2}$ with $r_d=\lceil\log(d+2)\rceil$ and the local cost scale $\mathfrak{e}_d=2^d$. On graph input this working bound is $D=\max(5,\delta)$ for the measured degree $\delta$. All logarithms have base two unless indicated. A reduction may call a subroutine whose time bound is proved later. Check its contract by counting requests, bounding the length of each request and charging the remaining work separately.

**Distinguish the two recursions.** In [6·17](6_auxiliary/17_recursion.md#6_auxiliary/17_recursion::thm::recursion) the aim is single exponential cost in the number of faithful letters. This algorithm is used locally. In [11·4](11_bounds/4_intersection.md#11_bounds/4_intersection::thm::faithful) the faithful degree can be large compared with $d$. Only the request count multiplies the recursive time. At a nonterminal node the condition $\mathfrak{q}_d<s+2$ absorbs that count into an absolute power of $s+2$. Along a branch the logarithms of the remaining degrees have a geometric sum.

**Trace an external input.** For example, [solvable transport](3_algebra/2_solvable.md#3_algebra/2_solvable::thm::solvable_cost) uses a fixed group class. At the [call site](5_positions/3_batches.md#5_positions/3_batches::prop::exact) identify the solvable group acting in that subroutine and check where the field characteristic is charged. In [7·2](7_vectors/2_alternating.md#7_vectors/2_alternating::prop::short) the first proof uses disjoint blocks of five letters. The [second proof](7_vectors/2_alternating.md#7_vectors/2_alternating::lem::second_bound) uses the tabloid form and the dimension bounds in [KMT](references.md#references::ref::KMT). The first proof suffices for all subsequent modules.

**Short route to the theorem.** In [6·18](6_auxiliary/18_algorithm.md#6_auxiliary/18_algorithm::lem::span) both applications use a single subspace. The ordered-tuple theorem and its ordinary corollary are further consequences. For height, [8·2](8_height/2_linear.md#8_height/2_linear::lem::coarse) needs the general estimate, the large-support argument and the strict drops. The [projective dimension estimate](8_height/2_linear.md#8_height/2_linear::lem::elementary), [linear height corollary](8_height/2_linear.md#8_height/2_linear::thm::linear_height) and [small-index calculation](8_height/2_linear.md#8_height/2_linear::lem::index) may be skipped. Keep the central-extension and tensor lemmas for the preliminary tasks in Chapter 10.

## The outline and the paper

The outline builds the proof in dependency order. The paper starts with graphs, proves fixed-parameter tractability in Chapter 12 and improves the local subspace algorithm in Chapters 13–16. The outline uses the improved algorithm from the outset. Consequently the numbering of the twelve chapters here differs from that of the sixteen chapters in the [paper](../Paper/README.md).

| Question | Outline | Paper, printed pages |
| --- | --- | --- |
| What is given and what is charged? | [1·1](1_model/1_target.md) and [1·2](1_model/2_machine.md) | Chapters 1–2, pp. 1–14 |
| How are components compared? | [12·1](12_graph/1_main.md#12_graph/1_main::thm::flags) | Proposition 3.15, p. 27 |
| Which local operations are allowed? | Chapters 2–5, starting with [2·1](2_groups/1_presentations.md) | Chapters 3–6, pp. 15–87 |
| How is an intersection reduced? | Chapters 7–10, starting with [7·1](7_vectors/1_slots.md) | Chapters 7–10, pp. 88–154 |
| Why is the polynomial exponent uniform? | [11·1](11_bounds/1_tasks.md) through [11·4](11_bounds/4_intersection.md#11_bounds/4_intersection::thm::faithful) | Chapters 11–12, especially Proposition 12.6 on p. 169 |
| Where does the single-exponential factor enter? | [6·1](6_auxiliary/1_forest.md) through [6·18](6_auxiliary/18_algorithm.md#6_auxiliary/18_algorithm::lem::span) | Chapters 13–16, especially Proposition 16.10 on p. 231 |
| Where is the result assembled? | [12·1](12_graph/1_main.md#12_graph/1_main::thm::main) | Theorem 1, statement on p. 2 and proof on p. 233 |

The additional arguments in [7·2](7_vectors/2_alternating.md) and [8·2](8_height/2_linear.md) appear in Appendices A and B. Appendix C explains the uses of the [external results](references.md).

## Reading order

The table lists Chapters 1 through 12 in dependency order. File IDs use the chapter number, a middle dot and the file number. For example, **2·2** opens [2_groups/2_sections](2_groups/2_sections.md) and **6·10** opens [6_auxiliary/10_paths](6_auxiliary/10_paths.md). **R** denotes the unnumbered bibliography.

- **1·1–1·2** specify graph words, work, ordered calls, substitution and the conversion to one algorithm.
- **2·1–2·4, 3·1–3·2, 4·1–4·2** give the group, algebra and table operations.
- **5·1–5·4** control positions, lift separation and agreement on regular fibers.
- **6·1–6·5** normalize the permutation domain and encode projective and semilinear actions. **6·6–6·10** reduce to common algebras and compare operators and paths. **6·11–6·14** combine the conditions at shared endpoints. **6·15–6·18** lift through the radical, count the recursion and obtain subspace transport.
- **7·1–7·6** use the auxiliary result for vector and affine problems. **8·1–8·3** prove the separate height estimates.
- **9·1–9·4, 10·1–10·3** build the structural reduction, including the abelian layers.
- **11·1–11·4, 12·1** establish the costs and return to graph isomorphism.

## File overview

| ID | File | Role | Key tags |
|:--|:--|:--|:--|
| R | [references](references.md) | Bibliographic keys and the locations of external results. | [`ref::LM`](references.md#references::ref::LM), [`ref::KL`](references.md#references::ref::KL), [`ref::GMP`](references.md#references::ref::GMP) |
| 1·1 | [1_model/1_target](1_model/1_target.md) | Specify the graph words, the witness and one uniform time bound. | [`def::instance`](1_model/1_target.md#1_model/1_target::def::instance), [`def::words`](1_model/1_target.md#1_model/1_target::def::words), [`def::uniform`](1_model/1_target.md#1_model/1_target::def::uniform), [`lem::padding`](1_model/1_target.md#1_model/1_target::lem::padding) |
| 1·2 | [1_model/2_machine](1_model/2_machine.md) | Replace ordered requests by algorithms and count visits in the resulting tree. | [`def::dialogue`](1_model/2_machine.md#1_model/2_machine::def::dialogue), [`lem::substitution`](1_model/2_machine.md#1_model/2_machine::lem::substitution), [`lem::tree`](1_model/2_machine.md#1_model/2_machine::lem::tree), [`lem::realization`](1_model/2_machine.md#1_model/2_machine::lem::realization) |
| 2·1 | [2_groups/1_presentations](2_groups/1_presentations.md) | Recover the full coset and impose agreement in a common image. | [`def::table`](2_groups/1_presentations.md#2_groups/1_presentations::def::table), [`lem::cosets`](2_groups/1_presentations.md#2_groups/1_presentations::lem::cosets), [`lem::agreement`](2_groups/1_presentations.md#2_groups/1_presentations::lem::agreement), [`lem::binary`](2_groups/1_presentations.md#2_groups/1_presentations::lem::binary) |
| 2·2 | [2_groups/2_sections](2_groups/2_sections.md) | Control linked simple factors and small sets of point tests. | [`lem::diagonals`](2_groups/2_sections.md#2_groups/2_sections::lem::diagonals), [`thm::short_points`](2_groups/2_sections.md#2_groups/2_sections::thm::short_points), [`lem::primitive`](2_groups/2_sections.md#2_groups/2_sections::lem::primitive), [`thm::cubic`](2_groups/2_sections.md#2_groups/2_sections::thm::cubic) |
| 2·3 | [2_groups/3_services](2_groups/3_services.md) | Bound work, request counts and sizes, and give the algorithms for small domains. | [`def::sizes`](2_groups/3_services.md#2_groups/3_services::def::sizes), [`lem::rates`](2_groups/3_services.md#2_groups/3_services::lem::rates), [`lem::primitive_order`](2_groups/3_services.md#2_groups/3_services::lem::primitive_order), [`lem::basic`](2_groups/3_services.md#2_groups/3_services::lem::basic), [`def::wreath`](2_groups/3_services.md#2_groups/3_services::def::wreath) |
| 2·4 | [2_groups/4_mass](2_groups/4_mass.md) | Bound the total number of strict subgroup changes on a fixed letter set. | [`def::mass`](2_groups/4_mass.md#2_groups/4_mass::def::mass), [`lem::size`](2_groups/4_mass.md#2_groups/4_mass::lem::size) |
| 3·1 | [3_algebra/1_fields](3_algebra/1_fields.md) | Compute over finite fields, split algebras and produce module isomorphisms. | [`lem::radical`](3_algebra/1_fields.md#3_algebra/1_fields::lem::radical), [`lem::module_isomorphism`](3_algebra/1_fields.md#3_algebra/1_fields::lem::module_isomorphism), [`thm::field_cost`](3_algebra/1_fields.md#3_algebra/1_fields::thm::field_cost) |
| 3·2 | [3_algebra/2_solvable](3_algebra/2_solvable.md) | Compute scalar preimages and solve transport for solvable groups. | [`lem::scalar_preimage`](3_algebra/2_solvable.md#3_algebra/2_solvable::lem::scalar_preimage), [`lem::line`](3_algebra/2_solvable.md#3_algebra/2_solvable::lem::line), [`thm::solvable_cost`](3_algebra/2_solvable.md#3_algebra/2_solvable::thm::solvable_cost) |
| 4·1 | [4_tables/1_labels](4_tables/1_labels.md) | Match restrictions of cosets by grouping and splitting rows. | [`lem::split`](4_tables/1_labels.md#4_tables/1_labels::lem::split), [`thm::sparse`](4_tables/1_labels.md#4_tables/1_labels::thm::sparse), [`cor::orbit`](4_tables/1_labels.md#4_tables/1_labels::cor::orbit), [`lem::subsets`](4_tables/1_labels.md#4_tables/1_labels::lem::subsets) |
| 4·2 | [4_tables/2_wreath](4_tables/2_wreath.md) | Reduce one explicit table to short requests over its original group. | [`lem::fixed`](4_tables/2_wreath.md#4_tables/2_wreath::lem::fixed), [`lem::active`](4_tables/2_wreath.md#4_tables/2_wreath::lem::active), [`thm::tables`](4_tables/2_wreath.md#4_tables/2_wreath::thm::tables) |
| 5·1 | [5_positions/1_support](5_positions/1_support.md) | Bound remaining simple factors and choose one solvable subgroup for every quotient. | [`def::slots`](5_positions/1_support.md#5_positions/1_support::def::slots), [`lem::five`](5_positions/1_support.md#5_positions/1_support::lem::five), [`lem::selection`](5_positions/1_support.md#5_positions/1_support::lem::selection), [`lem::residual`](5_positions/1_support.md#5_positions/1_support::lem::residual) |
| 5·2 | [5_positions/2_lifts](5_positions/2_lifts.md) | Separate matrix lifts up to units of an algebra, including its radical. | [`lem::units`](5_positions/2_lifts.md#5_positions/2_lifts::lem::units), [`lem::unit_test`](5_positions/2_lifts.md#5_positions/2_lifts::lem::unit_test), [`thm::separate`](5_positions/2_lifts.md#5_positions/2_lifts::thm::separate) |
| 5·3 | [5_positions/3_batches](5_positions/3_batches.md) | Align a cyclic span, reuse a child answer and restore exact transport. | [`def::mixed`](5_positions/3_batches.md#5_positions/3_batches::def::mixed), [`lem::entry_coset`](5_positions/3_batches.md#5_positions/3_batches::lem::entry_coset), [`prop::exact`](5_positions/3_batches.md#5_positions/3_batches::prop::exact) |
| 5·4 | [5_positions/4_ordinary](5_positions/4_ordinary.md) | Intersect position actions and bound the cost of local batches. | [`def::tasks`](5_positions/4_ordinary.md#5_positions/4_ordinary::def::tasks), [`lem::equalizer`](5_positions/4_ordinary.md#5_positions/4_ordinary::lem::equalizer), [`thm::local`](5_positions/4_ordinary.md#5_positions/4_ordinary::thm::local) |
| 6·1 | [6_auxiliary/1_forest](6_auxiliary/1_forest.md) | Bound the total index of all enumerated subgroup changes using one forest. | [`lem::narrow`](6_auxiliary/1_forest.md#6_auxiliary/1_forest::lem::narrow), [`thm::forest`](6_auxiliary/1_forest.md#6_auxiliary/1_forest::thm::forest), [`cor::short`](6_auxiliary/1_forest.md#6_auxiliary/1_forest::cor::short) |
| 6·2 | [6_auxiliary/2_tables](6_auxiliary/2_tables.md) | Solve additional permutation tables, test specified labels and lift algebra units. | [`lem::tables`](6_auxiliary/2_tables.md#6_auxiliary/2_tables::lem::tables), [`def::pair`](6_auxiliary/2_tables.md#6_auxiliary/2_tables::def::pair), [`lem::specified`](6_auxiliary/2_tables.md#6_auxiliary/2_tables::lem::specified), [`lem::lift`](6_auxiliary/2_tables.md#6_auxiliary/2_tables::lem::lift) |
| 6·3 | [6_auxiliary/3_representations](6_auxiliary/3_representations.md) | Distinguish subgroup orbits and realize labels as distinct lines. | [`thm::universal`](6_auxiliary/3_representations.md#6_auxiliary/3_representations::thm::universal), [`cor::labels`](6_auxiliary/3_representations.md#6_auxiliary/3_representations::cor::labels) |
| 6·4 | [6_auxiliary/4_characters](6_auxiliary/4_characters.md) | Induce a small representation with a chosen central character. | [`lem::decomposition`](6_auxiliary/4_characters.md#6_auxiliary/4_characters::lem::decomposition), [`lem::alternating`](6_auxiliary/4_characters.md#6_auxiliary/4_characters::lem::alternating), [`thm::small`](6_auxiliary/4_characters.md#6_auxiliary/4_characters::thm::small) |
| 6·5 | [6_auxiliary/5_encoding](6_auxiliary/5_encoding.md) | Enforce semilinear tensor motions by a common operator domain. | [`def::motion`](6_auxiliary/5_encoding.md#6_auxiliary/5_encoding::def::motion), [`lem::paths`](6_auxiliary/5_encoding.md#6_auxiliary/5_encoding::lem::paths), [`thm::encode`](6_auxiliary/5_encoding.md#6_auxiliary/5_encoding::thm::encode) |
| 6·6 | [6_auxiliary/6_projections](6_auxiliary/6_projections.md) | Maintain both projection conditions inside one algebra with opposite multiplication on the second side. | [`lem::project`](6_auxiliary/6_projections.md#6_auxiliary/6_projections::lem::project), [`lem::cut`](6_auxiliary/6_projections.md#6_auxiliary/6_projections::lem::cut), [`thm::projection`](6_auxiliary/6_projections.md#6_auxiliary/6_projections::thm::projection) |
| 6·7 | [6_auxiliary/7_descent](6_auxiliary/7_descent.md) | Choose a strict split and reduce scalar defects to signs at fixed components. | [`thm::descent`](6_auxiliary/7_descent.md#6_auxiliary/7_descent::thm::descent), [`lem::signs`](6_auxiliary/7_descent.md#6_auxiliary/7_descent::lem::signs), [`thm::rectangle`](6_auxiliary/7_descent.md#6_auxiliary/7_descent::thm::rectangle) |
| 6·8 | [6_auxiliary/8_prescriptions](6_auxiliary/8_prescriptions.md) | Find a small invariant space and force a shared change of basis. | [`lem::escape`](6_auxiliary/8_prescriptions.md#6_auxiliary/8_prescriptions::lem::escape), [`thm::anchor`](6_auxiliary/8_prescriptions.md#6_auxiliary/8_prescriptions::thm::anchor), [`cor::operators`](6_auxiliary/8_prescriptions.md#6_auxiliary/8_prescriptions::cor::operators) |
| 6·9 | [6_auxiliary/9_centers](6_auxiliary/9_centers.md) | Test operator assignments while preserving field motion on the centers. | [`def::centers`](6_auxiliary/9_centers.md#6_auxiliary/9_centers::def::centers), [`thm::moving`](6_auxiliary/9_centers.md#6_auxiliary/9_centers::thm::moving) |
| 6·10 | [6_auxiliary/10_paths](6_auxiliary/10_paths.md) | Check the scalar consistency of paths and isolate the first nonproportional family. | [`lem::edge`](6_auxiliary/10_paths.md#6_auxiliary/10_paths::lem::edge), [`lem::scalar`](6_auxiliary/10_paths.md#6_auxiliary/10_paths::lem::scalar), [`thm::paths`](6_auxiliary/10_paths.md#6_auxiliary/10_paths::thm::paths) |
| 6·11 | [6_auxiliary/11_batches](6_auxiliary/11_batches.md) | Cover a transitive set and compare necessary arrows over each parent. | [`def::cosets`](6_auxiliary/11_batches.md#6_auxiliary/11_batches::def::cosets), [`lem::cover`](6_auxiliary/11_batches.md#6_auxiliary/11_batches::lem::cover), [`lem::convert`](6_auxiliary/11_batches.md#6_auxiliary/11_batches::lem::convert), [`lem::batch`](6_auxiliary/11_batches.md#6_auxiliary/11_batches::lem::batch) |
| 6·12 | [6_auxiliary/12_subfields](6_auxiliary/12_subfields.md) | Use Frobenius ratios to remove common word ambiguities. | [`lem::form`](6_auxiliary/12_subfields.md#6_auxiliary/12_subfields::lem::form), [`lem::ratios`](6_auxiliary/12_subfields.md#6_auxiliary/12_subfields::lem::ratios), [`thm::subfields`](6_auxiliary/12_subfields.md#6_auxiliary/12_subfields::thm::subfields) |
| 6·13 | [6_auxiliary/13_synchronization](6_auxiliary/13_synchronization.md) | Enforce simultaneous center conditions by decreasing the dimension or the degree. | [`lem::tree`](6_auxiliary/13_synchronization.md#6_auxiliary/13_synchronization::lem::tree), [`lem::large`](6_auxiliary/13_synchronization.md#6_auxiliary/13_synchronization::lem::large), [`lem::pencils`](6_auxiliary/13_synchronization.md#6_auxiliary/13_synchronization::lem::pencils), [`thm::sync`](6_auxiliary/13_synchronization.md#6_auxiliary/13_synchronization::thm::sync) |
| 6·14 | [6_auxiliary/14_components](6_auxiliary/14_components.md) | Charge only the invariant subspace and transfer the returned conditions to physical pairs. | [`def::requests`](6_auxiliary/14_components.md#6_auxiliary/14_components::def::requests), [`lem::proper`](6_auxiliary/14_components.md#6_auxiliary/14_components::lem::proper), [`lem::return`](6_auxiliary/14_components.md#6_auxiliary/14_components::lem::return), [`thm::component`](6_auxiliary/14_components.md#6_auxiliary/14_components::thm::component) |
| 6·15 | [6_auxiliary/15_layers](6_auxiliary/15_layers.md) | Lift through one quotient with two residual embeddings and a common unit. | [`lem::quotient`](6_auxiliary/15_layers.md#6_auxiliary/15_layers::lem::quotient), [`lem::realize`](6_auxiliary/15_layers.md#6_auxiliary/15_layers::lem::realize), [`thm::layer`](6_auxiliary/15_layers.md#6_auxiliary/15_layers::thm::layer) |
| 6·16 | [6_auxiliary/16_restriction](6_auxiliary/16_restriction.md) | Use the residue test and the layer tests until the first necessary cut. | [`lem::residue`](6_auxiliary/16_restriction.md#6_auxiliary/16_restriction::lem::residue), [`thm::restrict`](6_auxiliary/16_restriction.md#6_auxiliary/16_restriction::thm::restrict) |
| 6·17 | [6_auxiliary/17_recursion](6_auxiliary/17_recursion.md) | Count exact requests, normalization splits and proper continuations together. | [`def::contract`](6_auxiliary/17_recursion.md#6_auxiliary/17_recursion::def::contract), [`lem::count`](6_auxiliary/17_recursion.md#6_auxiliary/17_recursion::lem::count), [`thm::recursion`](6_auxiliary/17_recursion.md#6_auxiliary/17_recursion::thm::recursion) |
| 6·18 | [6_auxiliary/18_algorithm](6_auxiliary/18_algorithm.md) | Transport one subspace by two commuting algebras, then treat tuples with one common correction. | [`thm::vectors`](6_auxiliary/18_algorithm.md#6_auxiliary/18_algorithm::thm::vectors), [`lem::span`](6_auxiliary/18_algorithm.md#6_auxiliary/18_algorithm::lem::span), [`thm::auxiliary`](6_auxiliary/18_algorithm.md#6_auxiliary/18_algorithm::thm::auxiliary), [`cor::ordinary`](6_auxiliary/18_algorithm.md#6_auxiliary/18_algorithm::cor::ordinary) |
| 7·1 | [7_vectors/1_slots](7_vectors/1_slots.md) | Split centers and turn elementary chief factors into lines on a fourth tensor power. | [`lem::chief_split`](7_vectors/1_slots.md#7_vectors/1_slots::lem::chief_split), [`prop::simple_slots`](7_vectors/1_slots.md#7_vectors/1_slots::prop::simple_slots), [`lem::isotropic_plane`](7_vectors/1_slots.md#7_vectors/1_slots::lem::isotropic_plane) |
| 7·2 | [7_vectors/2_alternating](7_vectors/2_alternating.md) | Use disjoint five-letter blocks to find a dual line and a family of small quotients. Check the estimate independently by linearization. | [`prop::short`](7_vectors/2_alternating.md#7_vectors/2_alternating::prop::short), [`cor::quotients`](7_vectors/2_alternating.md#7_vectors/2_alternating::cor::quotients), [`lem::second_bound`](7_vectors/2_alternating.md#7_vectors/2_alternating::lem::second_bound) |
| 7·3 | [7_vectors/3_coordinates](7_vectors/3_coordinates.md) | Compress the large alternating slots and retain the scalar information. | [`lem::labels`](7_vectors/3_coordinates.md#7_vectors/3_coordinates::lem::labels), [`prop::reduce`](7_vectors/3_coordinates.md#7_vectors/3_coordinates::prop::reduce), [`lem::coordinate`](7_vectors/3_coordinates.md#7_vectors/3_coordinates::lem::coordinate) |
| 7·4 | [7_vectors/4_sources](7_vectors/4_sources.md) | Trace prime-field subquotients and bound coordinate weights with or without a source. | [`def::source`](7_vectors/4_sources.md#7_vectors/4_sources::def::source), [`lem::inherit`](7_vectors/4_sources.md#7_vectors/4_sources::lem::inherit), [`thm::cost`](7_vectors/4_sources.md#7_vectors/4_sources::thm::cost), [`lem::weights`](7_vectors/4_sources.md#7_vectors/4_sources::lem::weights) |
| 7·5 | [7_vectors/5_entries](7_vectors/5_entries.md) | Use the auxiliary algorithm for the span at a batch and solve the inner support table. | [`lem::supports`](7_vectors/5_entries.md#7_vectors/5_entries::lem::supports), [`prop::mixed`](7_vectors/5_entries.md#7_vectors/5_entries::prop::mixed), [`prop::leaf`](7_vectors/5_entries.md#7_vectors/5_entries::prop::leaf), [`lem::choose`](7_vectors/5_entries.md#7_vectors/5_entries::lem::choose) |
| 7·6 | [7_vectors/6_affine](7_vectors/6_affine.md) | Separate external requests from internal vector work. | [`lem::unique_minimal`](7_vectors/6_affine.md#7_vectors/6_affine::lem::unique_minimal), [`lem::local_affine`](7_vectors/6_affine.md#7_vectors/6_affine::lem::local_affine), [`thm::vector`](7_vectors/6_affine.md#7_vectors/6_affine::thm::vector) |
| 8·1 | [8_height/1_prices](8_height/1_prices.md) | Define integer prices, the two action conditions and the inductive range. | [`def::price`](8_height/1_prices.md#8_height/1_prices::def::price), [`lem::dyadic`](8_height/1_prices.md#8_height/1_prices::lem::dyadic), [`lem::nonalternating`](8_height/1_prices.md#8_height/1_prices::lem::nonalternating), [`def::height_data`](8_height/1_prices.md#8_height/1_prices::def::height_data), [`def::induction`](8_height/1_prices.md#8_height/1_prices::def::induction) |
| 8·2 | [8_height/2_linear](8_height/2_linear.md) | Bound height by group order and prove the strict drops for proper projections. | [`lem::coarse`](8_height/2_linear.md#8_height/2_linear::lem::coarse), [`lem::below`](8_height/2_linear.md#8_height/2_linear::lem::below), [`lem::proper_nonalt`](8_height/2_linear.md#8_height/2_linear::lem::proper_nonalt), [`lem::proper_alt`](8_height/2_linear.md#8_height/2_linear::lem::proper_alt) |
| 8·3 | [8_height/3_closure](8_height/3_closure.md) | Prove section closure and compute characteristic witnesses. | [`lem::sections`](8_height/3_closure.md#8_height/3_closure::lem::sections), [`thm::height`](8_height/3_closure.md#8_height/3_closure::thm::height), [`thm::compute`](8_height/3_closure.md#8_height/3_closure::thm::compute) |
| 9·1 | [9_structure/1_matching](9_structure/1_matching.md) | Retain both sets of row constraints and propagate each proposed root map through a whole component. | [`def::ordinary`](9_structure/1_matching.md#9_structure/1_matching::def::ordinary), [`lem::propagate`](9_structure/1_matching.md#9_structure/1_matching::lem::propagate), [`thm::diagonal`](9_structure/1_matching.md#9_structure/1_matching::thm::diagonal) |
| 9·2 | [9_structure/2_layers](9_structure/2_layers.md) | Match the first nonabelian rows and restore their correlations. | [`def::schedule`](9_structure/2_layers.md#9_structure/2_layers::def::schedule), [`prop::layer`](9_structure/2_layers.md#9_structure/2_layers::prop::layer), [`prop::first`](9_structure/2_layers.md#9_structure/2_layers::prop::first) |
| 9·3 | [9_structure/3_alignment](9_structure/3_alignment.md) | Align the two projections while retaining their original links. | [`lem::alternative`](9_structure/3_alignment.md#9_structure/3_alignment::lem::alternative), [`prop::expand`](9_structure/3_alignment.md#9_structure/3_alignment::prop::expand), [`prop::align`](9_structure/3_alignment.md#9_structure/3_alignment::prop::align) |
| 9·4 | [9_structure/4_common](9_structure/4_common.md) | Recover the intersection from the distinguished actions and count the children of both stages. | [`prop::propagation`](9_structure/4_common.md#9_structure/4_common::prop::propagation), [`lem::pure`](9_structure/4_common.md#9_structure/4_common::lem::pure), [`thm::second`](9_structure/4_common.md#9_structure/4_common::thm::second), [`lem::children`](9_structure/4_common.md#9_structure/4_common::lem::children) |
| 10·1 | [10_abelian/1_equations](10_abelian/1_equations.md) | Pull back one entry, correlate independent copies and solve the nonprincipal equations. | [`lem::entry`](10_abelian/1_equations.md#10_abelian/1_equations::lem::entry), [`lem::copies`](10_abelian/1_equations.md#10_abelian/1_equations::lem::copies), [`prop::equation`](10_abelian/1_equations.md#10_abelian/1_equations::prop::equation), [`prop::nonprincipal`](10_abelian/1_equations.md#10_abelian/1_equations::prop::nonprincipal) |
| 10·2 | [10_abelian/2_homogeneous](10_abelian/2_homogeneous.md) | Count the supporters of a simple type and split the vector task. | [`lem::support`](10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::lem::support), [`lem::cyclic`](10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::lem::cyclic), [`prop::split`](10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::prop::split) |
| 10·3 | [10_abelian/3_preliminary](10_abelian/3_preliminary.md) | Isolate a large characteristic factor and restore coupled coordinates. | [`thm::heavy`](10_abelian/3_preliminary.md#10_abelian/3_preliminary::thm::heavy), [`lem::aggregate`](10_abelian/3_preliminary.md#10_abelian/3_preliminary::lem::aggregate), [`cor::charges`](10_abelian/3_preliminary.md#10_abelian/3_preliminary::cor::charges) |
| 11·1 | [11_bounds/1_tasks](11_bounds/1_tasks.md) | Give a decreasing rank, sum the fourth powers of task masses and build covers. | [`lem::path`](11_bounds/1_tasks.md#11_bounds/1_tasks::lem::path), [`lem::transitions`](11_bounds/1_tasks.md#11_bounds/1_tasks::lem::transitions), [`lem::count`](11_bounds/1_tasks.md#11_bounds/1_tasks::lem::count), [`lem::covers`](11_bounds/1_tasks.md#11_bounds/1_tasks::lem::covers) |
| 11·2 | [11_bounds/2_reduction](11_bounds/2_reduction.md) | Bound current tops, trace every source and count the calls leaving a reduction. | [`lem::data`](11_bounds/2_reduction.md#11_bounds/2_reduction::lem::data), [`prop::origin`](11_bounds/2_reduction.md#11_bounds/2_reduction::prop::origin), [`prop::pass`](11_bounds/2_reduction.md#11_bounds/2_reduction::prop::pass) |
| 11·3 | [11_bounds/3_small](11_bounds/3_small.md) | Solve the small-order cases and cyclic extensions without the faithful recurrence. | [`lem::irreducible`](11_bounds/3_small.md#11_bounds/3_small::lem::irreducible), [`thm::small`](11_bounds/3_small.md#11_bounds/3_small::thm::small) |
| 11·4 | [11_bounds/4_intersection](11_bounds/4_intersection.md) | Convert log order to faithful degree and prove the polynomial bound on the recursion tree. | [`lem::trivial`](11_bounds/4_intersection.md#11_bounds/4_intersection::lem::trivial), [`thm::faithful`](11_bounds/4_intersection.md#11_bounds/4_intersection::thm::faithful), [`cor::quotient`](11_bounds/4_intersection.md#11_bounds/4_intersection::cor::quotient) |
| 12·1 | [12_graph/1_main](12_graph/1_main.md) | Use one string per layer, match connected components and return a vertex bijection. | [`lem::extension`](12_graph/1_main.md#12_graph/1_main::lem::extension), [`thm::flags`](12_graph/1_main.md#12_graph/1_main::thm::flags), [`lem::service`](12_graph/1_main.md#12_graph/1_main::lem::service), [`thm::main`](12_graph/1_main.md#12_graph/1_main::thm::main), [`cor::window`](12_graph/1_main.md#12_graph/1_main::cor::window) |

## Dependencies

Read the graph from bottom to top. An arrow $A\to B$ means that $B$ uses $A$. The static diagram retains the same reachability with the fewest arrows. When a path through other files already connects $A$ to $B$, the diagram omits the direct arrow.

The [interactive graph](https://xuda-ye-math.github.io/Graph-Isomorphism/Pseudo-Proofs/dependencies.html) covers 54 files, comprising 339 mathematical entries and 21 references. Start with the [main theorem](dependencies.html#12_graph%2F1_main%3A%3Athm%3A%3Amain) and choose **Prerequisites** to work backwards. Search by file ID (`6·3`), tag (`thm::main`), paper label (`Proposition 12.6` or `Lemma A.3`) or printed page (`p. 233`). The query `pdf 242` finds the same page by counting from the cover. Each result links to the corresponding statement, equation, section or bibliography entry. Theorem 1 has separate links to the statement and proof.

For offline use, open [dependencies.html](dependencies.html) in a browser. **Read** shows the text and formulas locally. Keep the `Paper` and `Pseudo-Proofs` directories side by side so that PDF and Markdown links also work.

File links are extracted from the declared imports and citations. Statement links are the explicit definition links and other cross-references in the text. They include background sources and the optional second proof. The graph records explicit references. An edge can point to a result used for context or for a second proof.

```mermaid
flowchart BT
    m12_1["12·1  Graph isomorphism"]
    m11_4["11·4  Faithful descent"]
    m11_3["11·3  Small quotients"]
    m11_2["11·2  One reduction"]
    m11_1["11·1  Tasks and covers"]
    m10_3["10·3  Preliminary tasks"]
    m10_2["10·2  Homogeneous tasks"]
    m10_1["10·1  Affine equations"]
    m9_4["9·4  Pure diagonals"]
    m9_3["9·3  Main supports"]
    m9_2["9·2  First projections"]
    m9_1["9·1  Linked rows"]
    m8_3["8·3  Characteristic layers"]
    m8_2["8·2  Proper projections"]
    m8_1["8·1  Prices and height"]
    m7_6["7·6  Affine transport"]
    m7_5["7·5  Two tables"]
    m7_4["7·4  Permutation sources"]
    m7_3["7·3  Genuine coordinates"]
    m7_2["7·2  Alternating modules"]
    m7_1["7·1  Tensor coordinates"]
    m6_18["6·18  Auxiliary transport"]
    m6_17["6·17  Recursion cost"]
    m6_16["6·16  Normalized restriction"]
    m6_15["6·15  Radical layers"]
    m6_14["6·14  Component comparison"]
    m6_13["6·13  Synchronization"]
    m6_12["6·12  Subfield forms"]
    m6_11["6·11  Indexed batches"]
    m6_10["6·10  Path comparisons"]
    m6_9["6·9  Moving centers"]
    m6_8["6·8  Identity coordinate"]
    m6_7["6·7  Strict descent"]
    m6_6["6·6  Common algebra"]
    m6_5["6·5  Moving blocks"]
    m6_4["6·4  Prescribed scalars"]
    m6_3["6·3  Label vectors"]
    m6_2["6·2  Tables and unit tests"]
    m6_1["6·1  Repeated normalization"]
    m5_4["5·4  Position agreement"]
    m5_3["5·3  Batch tables"]
    m5_2["5·2  Lift separation"]
    m5_1["5·1  Small supports"]
    m4_2["4·2  Table matching"]
    m4_1["4·1  Sparse labels"]
    m3_2["3·2  Solvable transport"]
    m3_1["3·1  Finite algebras"]
    m2_4["2·4  Subgroup chains"]
    m2_3["2·3  Short requests"]
    m2_2["2·2  Simple sections"]
    m2_1["2·1  Groups and cosets"]
    m1_2["1·2  Work and calls"]
    m1_1["1·1  Graph inputs"]
    R["R  References"]
    m11_4 --> m12_1
    m11_3 --> m11_4
    m11_2 --> m11_4
    m10_2 --> m11_3
    m11_1 --> m11_2
    m10_3 --> m11_1
    m10_2 --> m10_3
    m9_4 --> m10_3
    m10_1 --> m10_2
    m9_2 --> m10_1
    m9_3 --> m9_4
    m9_2 --> m9_3
    m9_1 --> m9_2
    m8_3 --> m9_2
    m7_6 --> m9_1
    m8_2 --> m8_3
    m8_1 --> m8_2
    m3_1 --> m8_2
    m2_4 --> m8_1
    m2_3 --> m8_1
    m7_5 --> m7_6
    m7_4 --> m7_5
    m6_18 --> m7_5
    m7_3 --> m7_4
    m7_2 --> m7_3
    m7_1 --> m7_3
    m5_3 --> m7_2
    m4_2 --> m7_1
    m3_1 --> m7_1
    m6_17 --> m6_18
    m6_16 --> m6_18
    m6_2 --> m6_17
    m6_1 --> m6_17
    m2_4 --> m6_17
    m6_15 --> m6_16
    m6_14 --> m6_15
    m6_13 --> m6_14
    m6_10 --> m6_14
    m6_12 --> m6_13
    m6_9 --> m6_13
    m6_11 --> m6_12
    m6_8 --> m6_11
    m6_7 --> m6_10
    m6_8 --> m6_9
    m6_7 --> m6_8
    m6_6 --> m6_7
    m6_5 --> m6_7
    m6_2 --> m6_6
    m6_4 --> m6_5
    m6_3 --> m6_5
    m6_2 --> m6_4
    m6_1 --> m6_4
    m3_1 --> m6_3
    m2_2 --> m6_3
    m5_4 --> m6_2
    m2_2 --> m6_1
    m5_3 --> m5_4
    m5_2 --> m5_3
    m4_1 --> m5_3
    m3_2 --> m5_3
    m5_1 --> m5_2
    m3_1 --> m5_2
    m2_3 --> m5_1
    m4_1 --> m4_2
    m2_3 --> m4_2
    m2_1 --> m4_1
    m3_1 --> m3_2
    m2_1 --> m3_2
    m2_2 --> m2_4
    m2_2 --> m2_3
    m1_2 --> m2_3
    m2_1 --> m2_2
    m1_1 --> m2_1
    R --> m2_1
    m1_1 --> m1_2
```
