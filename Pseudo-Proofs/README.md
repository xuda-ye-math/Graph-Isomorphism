# Graph Isomorphism at Bounded Maximum Degree is FPT

**Xuda Ye, Deming Chu and Guang Lin**

Given two simple undirected graphs $G,H$ of order $n$, how much remains to be learned after finding one isomorphism? Every other match is obtained by composing it with an automorphism. The [main theorem](12_graph/1_main.md#12_graph/1_main::thm::main) gives a deterministic algorithm that returns **a generating set for each full automorphism group**, even when the two graphs are not isomorphic. It also gives the decision bit and, on success, one isomorphism. For maximum degree at most $d$ its worst-case bit cost is

$$
             T(n,d)\le C 2^{a\lceil\log(d+2)\rceil^2}(n+2)^b
                   \qquad (n,d\ge0).
$$

For $n\ge2$ and $d\ge1$ the equivalent bound is $d^{O(\log d)}n^{O(1)}$. The constants are absolute. The program measures the degree from the adjacency lists and accepts disconnected graphs. The [polynomial range](12_graph/1_main.md#12_graph/1_main::cor::window) includes $\log(d+2)=O(\sqrt{\log(n+2)})$.

[Proof reader](dependencies.html) · [Interactive graph](dependencies.html?graph=1) · [Reading order](#reading-order) · [File overview](#file-overview) · [Dependencies](#dependencies) · [Sources](references.md)

The [paper](../Paper/main.pdf) and this outline give the same three bounds and the same output. Theorem 1 is [stated on p. 2](../Paper/main.pdf#page=13) and [proved on p. 278](../Paper/main.pdf#page=289). Both proofs use [one restriction at a time](../Paper/main.pdf#page=138), a [square-root cut in the block trees](../Paper/main.pdf#page=162) and [separate tests on heavy and light positions](../Paper/main.pdf#page=240). The LaTeX source comments give the corresponding outline entries.

## Three bounds from the same reduction

All three algorithms return the same [output word](1_model/1_target.md#1_model/1_target::def::words). The [transfer](12_graph/1_main.md#12_graph/1_main::thm::transfer) treats ordinary transport as a routine whose local time can change while its number of requests stays polynomial.

| Method | Worst-case bit cost | Proof |
| --- | --- | --- |
| Enumerate the allowed permutations of one batch. Return all successful choices as a single coset. | $2^{O(d\log(d+2))}(n+2)^{O(1)}$ | [Batch enumeration](12_graph/1_main.md#12_graph/1_main::thm::first) |
| Compare the same spans up to a unit of a commuting algebra. | $2^{O(d)}(n+2)^{O(1)}$ | [Subspace transport](12_graph/1_main.md#12_graph/1_main::thm::linear) |
| Separate the cross-characteristic coordinates and change the matrix groups acting on the others. | $2^{O((\log(d+2))^2)}(n+2)^{O(1)}$ | [Theorem 1](12_graph/1_main.md#12_graph/1_main::thm::main) |

The same calculation gives [transport in explicit actions](11_bounds/4_intersection.md#11_bounds/4_intersection::cor::explicit). For $t\ge5$ and a permutation quotient $G\in\widehat\Gamma_t$, internal coset intersection, compatible-table matching and string transport take $2^{O(\log^2(t+2))}N^{O(1)}$ bit operations with the [input measure](2_groups/3_services.md#2_groups/3_services::def::sizes) $N$ at $d=t$. A nonempty answer gives a representative lift and generators for the full preimage of the source subgroup on the original cover.

## Recovering all the maps

We compose from left to right. When a map $\sigma:G\to H$ exists, the two returned groups describe the same set of isomorphisms,
$$
        \operatorname{Iso}(G,H)
                 =\operatorname{Aut}(G)\sigma=\sigma\operatorname{Aut}(H).
$$
A [rooted trial](12_graph/1_main.md#12_graph/1_main::lem::root) on two copies gives the point stabilizer. Moving the image of that one root supplies [the other cosets](12_graph/1_main.md#12_graph/1_main::lem::connected). On repeated components the internal groups move vertices inside the copies and [adjacent exchanges](12_graph/1_main.md#12_graph/1_main::lem::copies) generate every permutation of equal copies. For example, three independent edges and three isolated vertices have $2^3\cdot 3!\cdot 3!=288$ automorphisms. Four independent edges and one isolated vertex have $2^4\cdot 4!=384$. The two graphs have the same order and maximum degree, yet different component multiplicities. A negative comparison must still return both groups.

**The Petersen graph.** With indices modulo five label its vertices by the two-element sets
$$
            u_i=\{2i,2i+1\},\qquad v_i=\{2i+2,2i+4\}.
$$
All ten pairs occur. The pairs disjoint from $u_i$ are $u_{i-1},u_{i+1},v_i$ and those disjoint from $v_i$ are $u_i,v_{i-2},v_{i+2}$. Thus adjacency is disjointness.

The five stars of pairs containing a specified letter are exactly the independent sets of size four. Indeed, given two intersecting pairs $\{a,b\},\{a,c\}$, a third meeting both and avoiding $a$ must be $\{b,c\}$. Only the three pairs of this triangle meet all three. Thus any four have a common letter. Every automorphism permutes the five stars, and the intersection of two stars recovers their unique vertex. Conversely every permutation of the letters induces an automorphism. This proves that the group is $S_5$ acting on the pairs.

The maps induced by $(0,1)$ and $(0,1,2,3,4)$ generate the group, since conjugating the transposition by powers of the cycle supplies the adjacent transpositions. A root stabilizer has order $2!\cdot 3!=12$, and there are ten possible root images. One map between two drawings therefore represents all 120 isomorphisms with these generators. On the second drawing use $\sigma^{-1}g\sigma$ for each source generator $g$.

## One restriction at a time

Suppose two cosets agree on the block permutation. A pair of elements with this property can still disagree inside a block. The [four tables](8_restriction/1_tables.md#8_restriction/1_tables::def::arrows) record all comparisons between the two lists of block bijections. A search can stop as soon as it finds one proper coset containing every possible answer. We [restart](8_restriction/1_tables.md#8_restriction/1_tables::prop::restart) inside that coset, preserving the relation between the two elements. Each restart at least halves the order of the group of pairs.

Inside one search we pass to a quotient only when we have a failing element there. Otherwise every row can be repaired separately. For a product of nonabelian simple groups, [propagation from a root](9_structure/2_links.md#9_structure/2_links::lem::propagation) decides which repairs agree along all links. For an elementary abelian layer, [projection to fixed spaces](10_abelian/1_projections.md#10_abelian/1_projections::def::projections) tests for a common translation. The search has a single chain of quotient calls. The number of restarts and the length of a chain multiply just once.

This argument adapts ideas from [Arunachalam, Dutt and Schatzki, Section 5](references.md#references::ref::ADS), including the affine construction they trace to [Hajiaghayi and JafariRaviz](references.md#references::ref::HJ). All actions and costs here are classical. The [local reduction](11_bounds/1_local.md#11_bounds/1_local::prop::localization) uses the deterministic table and vector algorithms in Chapters 4 and 7.

## How to check the bound

1. **Count the questions.** A large explicit group list can be used locally. Sending a new recursive question for each element could change the exponent. The [coset tree](4_tables/3_chains.md#4_tables/3_chains::thm::chain) has polynomially many leaves in the number of rows. At each star [table matching](4_tables/4_match.md#4_tables/4_match::thm::tables) uses the actual permutation image. This distinction matters when a star has more than $d$ children.
2. **Trace each source.** Both [moving rows](10_abelian/1_projections.md#10_abelian/1_projections::lem::moving) and [pairs over a chief factor](11_bounds/3_small.md#11_bounds/3_small::lem::paired_source) supply a permutation source. The [source estimate](7_vectors/4_sources.md#7_vectors/4_sources::thm::cost) counts the slots in the original module before forming any tensor power.
3. **Use the same subgroup on both sides.** The [movement estimate](5_positions/7_movement.md#5_positions/7_movement::thm::simultaneous) counts commuting blocks with their multiplicities. The [index bound](5_positions/8_supplement.md#5_positions/8_supplement::thm::supplement_index) measures the same perfect lifts on heavy and light positions. Follow the [two representations](5_positions/15_actions.md#5_positions/15_actions::thm::two) and [iteration](5_positions/16_iteration.md#5_positions/16_iteration::thm::named_transport) for the cost of handling the fixed names.
4. **Restore the scalars.** The [rational lines](3_algebra/8_orthogonal.md#3_algebra/8_orthogonal::cor::fourth) refine the fourth tensor power into [coordinates](7_vectors/3_coordinates.md#7_vectors/3_coordinates::lem::refined). One [scalar layer](6_auxiliary/20_scalar.md#6_auxiliary/20_scalar::thm::scalar) names the heavy positions. Pull the entire answer back before requiring equality of the [coordinate vectors](7_vectors/3_coordinates.md#7_vectors/3_coordinates::lem::coordinate). After the table match, test equality again in the [original vector space](7_vectors/5_entries.md#7_vectors/5_entries::prop::leaf).
5. **Sum the work.** After the [square-root cut](11_bounds/4_intersection.md#11_bounds/4_intersection::lem::cut), group the terminal block labels by their parents. A [second localization](11_bounds/4_intersection.md#11_bounds/4_intersection::lem::candidates) leaves a local group of [short log order](11_bounds/3_small.md#11_bounds/3_small::thm::small) and a diagonal test on two disjoint copies. In the [faithful recurrence](11_bounds/4_intersection.md#11_bounds/4_intersection::thm::faithful), only the logarithms of the call counts enter the geometric sum along a branch. Multiply by the maximum local cost after bounding all visits.

**Choosing a route in the graph.** In the statement view open [enumeration](dependencies.html?graph=1#12_graph%2F1_main%3A%3Athm%3A%3Afirst), [single-exponential time](dependencies.html?graph=1#12_graph%2F1_main%3A%3Athm%3A%3Alinear) or [the main bound](dependencies.html?graph=1#12_graph%2F1_main%3A%3Athm%3A%3Amain) and select **Prerequisites**. The three views use the same [criterion for coordinates](7_vectors/3_coordinates.md#7_vectors/3_coordinates::def::projections). Only the third calls for a refinement.

**String algorithms.** For the first two bounds the [cubic string bound](2_groups/1_presentations.md#2_groups/1_presentations::cor::cubic_strings) uses [Babai](references.md#references::ref::Babai) with the cubic logarithmic estimate of [Helfgott](references.md#references::ref::Helfgott). The last uses the [squared logarithm](2_groups/1_presentations.md#2_groups/1_presentations::cor::square_strings) for arbitrary permutation groups from [Hajiaghayi and JafariRaviz, version 2](references.md#references::ref::HJ). In particular the routine must supply generators for the full color stabilizer. Their bounded-degree graph theorem enters only the comparison in [12·1](12_graph/1_main.md#12_graph/1_main::cor::window).

The numbered files give the proofs and identify the external inputs. All logarithms are binary.

## Notation

All actions on the graph and on the transport cosets are on the right. The group calculations use the internal bound $d\ge5$ computed from the measured degree at the graph interface.

| Symbol | Meaning |
|:--|:--|
| $r_d,\ \mathfrak q_d$ | Rounded logarithm $\lceil\log(d+2)\rceil$ and record scale $2^{r_d^2}$ in [2·3](2_groups/3_services.md#2_groups/3_services::def::sizes). |
| $\mathfrak{s}(d,N),\ \mathsf F(d)$ | Scale $(d+2)(1+\lceil\log N\rceil)$ for the [faithful auxiliary degree](2_groups/3_services.md#2_groups/3_services::def::sizes) and exponent for local work in [ordinary transport](7_vectors/5_entries.md#7_vectors/5_entries::def::oracle). |
| $\Delta(T),\ Y(T)$ | A local domain for identifying a simple group and a compact faithful domain for its automorphisms in [2·5](2_groups/5_compact.md#2_groups/5_compact::def::compact). |
| $w_i,\ W,\ \mathfrak r$ | Bits per vector, total weight and local threshold in [5·5](5_positions/5_frames.md#5_positions/5_frames::def::linear_positions). The integer $\mathfrak r$ also bounds the rounded logarithm of the number of positions. |
| $\ell_i,\ \Lambda_t,\ \omega(I)$ | Local log order, cost at a [support threshold](5_positions/1_support.md#5_positions/1_support::def::width_cost) and sum of the [binary lengths](6_auxiliary/19_light.md#6_auxiliary/19_light::def::widths) of the rounded widths. |
| $\operatorname{mov}_{\mathcal I}(Y),\ K^{\mathrm{lin}}_{\mathfrak r}(S)$ | Sum of the dimensions of the difference spaces and the codimensions of the fixed spaces, and the group generated by [perfect subgroups of movement at most $4\mathfrak r$](5_positions/5_frames.md#5_positions/5_frames::def::linear_positions). |
| $\Sigma,\ \rho_*$ | Sum of log minimum indices on the original slots and the first cutoff for [retaining letters](7_vectors/3_coordinates.md#7_vectors/3_coordinates::def::profile). |
| $s,\ v,\ \mathsf R_{d,\mathsf F}(s)$ | Current faithful degree, proposed child degree and [recursive cost](11_bounds/4_intersection.md#11_bounds/4_intersection::thm::faithful) for the chosen ordinary routine. Recurse when $s>d$ and $v^4\le s^3$. |
| $P,\ L_\alpha,\ \widetilde G$ | Block image, action within a block and [group of pairs](8_restriction/1_tables.md#8_restriction/1_tables::def::cover) with the same block permutation. |
| $g_H(Y),\ a_L(Y)$ | [Movement on the heavy positions and support size on the light positions](5_positions/5_frames.md#5_positions/5_frames::def::induced). |
| $\tau(G),\ \beta(G)$ | [Additive mass](2_groups/4_mass.md#2_groups/4_mass::def::mass) and [product of nonabelian factor orders](2_groups/1_presentations.md#2_groups/1_presentations::def::parameters). |
| $u_\star,\ \lambda_\star$ | Bound on the position count and the cutoff for [light positions](7_vectors/3_coordinates.md#7_vectors/3_coordinates::prop::reduce) in the refined construction. |
| $W_c,\ U_c$ | Inherited total width and the decreasing [quadratic weight](5_positions/16_iteration.md#5_positions/16_iteration::def::iteration) in the two representations. |

## Reading order

Read [12·1](12_graph/1_main.md) first for the graph problem, then follow the files in the table for a proof in dependency order. **R** denotes the bibliography. File numbers match their paths, so **5·10** refers to `5_positions/10_kernels.md`.

- **1·1–2·5** specify the computation, the quotient and table operations, and compact actions.
- **3·1–3·4** develop the algebraic and affine reductions. **3·5–3·8** handle representations in a different characteristic. **4·1–4·4** control the number of table requests.
- **5·1–5·4** develop the batch comparison. **5·5–5·8** detect perfect groups using frames and light support. **5·9–5·16** solve transport on fixed matrix positions.
- **6·1–6·18** give the single-exponential subspace algorithm. **6·19–6·20** give the mixed and scalar comparisons.
- **7·1–7·6** build the ordinary and affine vector algorithms. **8·1** reduces intersection to one restriction. **9·1–9·2** and **10·1** give the nonabelian and abelian steps.
- **11·1–11·4** bound the degree by grouping terminal blocks by parent and close the recursion. **12·1** specializes the bound to graphs and recovers both groups.

**A shorter route to FPT.** Start with [enumeration](5_positions/4_ordinary.md#5_positions/4_ordinary::lem::elementary_span) and [mixed batches](6_auxiliary/19_light.md#6_auxiliary/19_light::prop::mixed). Use the [first restriction](7_vectors/3_coordinates.md#7_vectors/3_coordinates::prop::initial) and [width sum](7_vectors/4_sources.md#7_vectors/4_sources::lem::width_sum) in [ordinary transport](7_vectors/5_entries.md#7_vectors/5_entries::prop::entries). Keep the alternating quotients and the coset tree. This proof can skip **3·5–3·8**, **5·5–5·16**, **6·1–6·18**, **6·20** and the refinement in **7·3**. The second bound adds **6·1–6·18**. The final bound uses both the refined coordinates and the fixed-position algorithm.

## File overview

| ID | File | Role | Key tags |
|:--|:--|:--|:--|
| R | [references](references.md) | Locate the external statements and the versions used here. | [`ref::HJ`](references.md#references::ref::HJ), [`ref::ADS`](references.md#references::ref::ADS), [`ref::Babai`](references.md#references::ref::Babai), [`ref::Helfgott`](references.md#references::ref::Helfgott), [`ref::KL`](references.md#references::ref::KL), [`ref::LM`](references.md#references::ref::LM), [`ref::HLM`](references.md#references::ref::HLM) |
| 1·1 | [1_model/1_target](1_model/1_target.md) | Specify the two input graphs and encode both automorphism groups on every reply. | [`def::instance`](1_model/1_target.md#1_model/1_target::def::instance), [`def::words`](1_model/1_target.md#1_model/1_target::def::words), [`def::uniform`](1_model/1_target.md#1_model/1_target::def::uniform), [`lem::padding`](1_model/1_target.md#1_model/1_target::lem::padding) |
| 1·2 | [1_model/2_machine](1_model/2_machine.md) | Account for local work, calls and input and output on one bit machine. | [`def::dialogue`](1_model/2_machine.md#1_model/2_machine::def::dialogue), [`lem::substitution`](1_model/2_machine.md#1_model/2_machine::lem::substitution), [`lem::tree`](1_model/2_machine.md#1_model/2_machine::lem::tree), [`lem::realization`](1_model/2_machine.md#1_model/2_machine::lem::realization) |
| 2·1 | [2_groups/1_presentations](2_groups/1_presentations.md) | Retain full cosets on covers and state the two string algorithms separately. | [`def::composition`](2_groups/1_presentations.md#2_groups/1_presentations::def::composition), [`lem::cosets`](2_groups/1_presentations.md#2_groups/1_presentations::lem::cosets), [`lem::binary`](2_groups/1_presentations.md#2_groups/1_presentations::lem::binary), [`cor::cubic_strings`](2_groups/1_presentations.md#2_groups/1_presentations::cor::cubic_strings), [`cor::square_strings`](2_groups/1_presentations.md#2_groups/1_presentations::cor::square_strings), [`lem::product`](2_groups/1_presentations.md#2_groups/1_presentations::lem::product) |
| 2·2 | [2_groups/2_sections](2_groups/2_sections.md) | Control linked simple factors and small sets of point tests. | [`lem::diagonals`](2_groups/2_sections.md#2_groups/2_sections::lem::diagonals), [`thm::short_points`](2_groups/2_sections.md#2_groups/2_sections::thm::short_points), [`lem::primitive`](2_groups/2_sections.md#2_groups/2_sections::lem::primitive), [`thm::cubic`](2_groups/2_sections.md#2_groups/2_sections::thm::cubic) |
| 2·3 | [2_groups/3_services](2_groups/3_services.md) | Separate local time and record lengths from the number of continuing calls. | [`def::sizes`](2_groups/3_services.md#2_groups/3_services::def::sizes), [`lem::rates`](2_groups/3_services.md#2_groups/3_services::lem::rates), [`lem::basic`](2_groups/3_services.md#2_groups/3_services::lem::basic), [`def::wreath`](2_groups/3_services.md#2_groups/3_services::def::wreath), [`lem::one`](2_groups/3_services.md#2_groups/3_services::lem::one), [`lem::paired`](2_groups/3_services.md#2_groups/3_services::lem::paired) |
| 2·4 | [2_groups/4_mass](2_groups/4_mass.md) | Bound the total number of strict subgroup changes on a fixed letter set. | [`def::mass`](2_groups/4_mass.md#2_groups/4_mass::def::mass), [`lem::size`](2_groups/4_mass.md#2_groups/4_mass::lem::size) |
| 2·5 | [2_groups/5_compact](2_groups/5_compact.md) | Build small faithful actions for automorphisms and translated coordinates. | [`lem::orbit_product`](2_groups/5_compact.md#2_groups/5_compact::lem::orbit_product), [`def::compact`](2_groups/5_compact.md#2_groups/5_compact::def::compact), [`lem::small_action`](2_groups/5_compact.md#2_groups/5_compact::lem::small_action), [`lem::translated`](2_groups/5_compact.md#2_groups/5_compact::lem::translated) |
| 3·1 | [3_algebra/1_fields](3_algebra/1_fields.md) | Compute over finite fields, split algebras and produce module isomorphisms. | [`lem::radical`](3_algebra/1_fields.md#3_algebra/1_fields::lem::radical), [`lem::module_isomorphism`](3_algebra/1_fields.md#3_algebra/1_fields::lem::module_isomorphism), [`thm::field_cost`](3_algebra/1_fields.md#3_algebra/1_fields::thm::field_cost) |
| 3·2 | [3_algebra/2_solvable](3_algebra/2_solvable.md) | Compute scalar preimages and solve transport for solvable groups. | [`lem::scalar_preimage`](3_algebra/2_solvable.md#3_algebra/2_solvable::lem::scalar_preimage), [`lem::line`](3_algebra/2_solvable.md#3_algebra/2_solvable::lem::line), [`thm::solvable_cost`](3_algebra/2_solvable.md#3_algebra/2_solvable::thm::solvable_cost) |
| 3·3 | [3_algebra/3_models](3_algebra/3_models.md) | List a small linear cover or certify a small group, and find commuting blocks. | [`def::classical`](3_algebra/3_models.md#3_algebra/3_models::def::classical), [`lem::families`](3_algebra/3_models.md#3_algebra/3_models::lem::families), [`lem::hyperbolic`](3_algebra/3_models.md#3_algebra/3_models::lem::hyperbolic), [`prop::models`](3_algebra/3_models.md#3_algebra/3_models::prop::models), [`lem::small_blocks`](3_algebra/3_models.md#3_algebra/3_models::lem::small_blocks) |
| 3·4 | [3_algebra/4_affine](3_algebra/4_affine.md) | Project affine actions to simple modules and handle a listed image with its solvable kernel. | [`lem::simple_quotients`](3_algebra/4_affine.md#3_algebra/4_affine::lem::simple_quotients), [`lem::translation_kernel`](3_algebra/4_affine.md#3_algebra/4_affine::lem::translation_kernel), [`lem::unique_minimal`](3_algebra/4_affine.md#3_algebra/4_affine::lem::unique_minimal), [`lem::listed_image`](3_algebra/4_affine.md#3_algebra/4_affine::lem::listed_image) |
| 3·5 | [3_algebra/5_linear](3_algebra/5_linear.md) | Lift inner actions, descend rational fixed spaces and find a dual orbit in special linear type. | [`def::dual`](3_algebra/5_linear.md#3_algebra/5_linear::def::dual), [`lem::linearize`](3_algebra/5_linear.md#3_algebra/5_linear::lem::linearize), [`lem::rational`](3_algebra/5_linear.md#3_algebra/5_linear::lem::rational), [`thm::special_linear`](3_algebra/5_linear.md#3_algebra/5_linear::thm::special_linear) |
| 3·6 | [3_algebra/6_unitary](3_algebra/6_unitary.md) | Expose a full matrix algebra on a central character space in unitary and symplectic type. | [`lem::parameters`](3_algebra/6_unitary.md#3_algebra/6_unitary::lem::parameters), [`def::twisted`](3_algebra/6_unitary.md#3_algebra/6_unitary::def::twisted), [`lem::matrix`](3_algebra/6_unitary.md#3_algebra/6_unitary::lem::matrix), [`lem::descent`](3_algebra/6_unitary.md#3_algebra/6_unitary::lem::descent) |
| 3·7 | [3_algebra/7_symplectic](3_algebra/7_symplectic.md) | Embed a tensor power in a small permutation module before taking duals. | [`lem::powers`](3_algebra/7_symplectic.md#3_algebra/7_symplectic::lem::powers), [`lem::embed`](3_algebra/7_symplectic.md#3_algebra/7_symplectic::lem::embed), [`thm::families`](3_algebra/7_symplectic.md#3_algebra/7_symplectic::thm::families) |
| 3·8 | [3_algebra/8_orthogonal](3_algebra/8_orthogonal.md) | Lift an additive subgroup over the input field and assemble all four families. | [`lem::elementary`](3_algebra/8_orthogonal.md#3_algebra/8_orthogonal::lem::elementary), [`lem::lift`](3_algebra/8_orthogonal.md#3_algebra/8_orthogonal::lem::lift), [`thm::orthogonal`](3_algebra/8_orthogonal.md#3_algebra/8_orthogonal::thm::orthogonal), [`cor::fourth`](3_algebra/8_orthogonal.md#3_algebra/8_orthogonal::cor::fourth) |
| 4·1 | [4_tables/1_labels](4_tables/1_labels.md) | Match restrictions of cosets by grouping and splitting rows. | [`lem::split`](4_tables/1_labels.md#4_tables/1_labels::lem::split), [`thm::sparse`](4_tables/1_labels.md#4_tables/1_labels::thm::sparse), [`cor::orbit`](4_tables/1_labels.md#4_tables/1_labels::cor::orbit), [`lem::subsets`](4_tables/1_labels.md#4_tables/1_labels::lem::subsets) |
| 4·2 | [4_tables/2_wreath](4_tables/2_wreath.md) | Control the primitive factors in a table and find the active alternating or listed columns. | [`lem::fixed`](4_tables/2_wreath.md#4_tables/2_wreath::lem::fixed), [`lem::support`](4_tables/2_wreath.md#4_tables/2_wreath::lem::support), [`def::columns`](4_tables/2_wreath.md#4_tables/2_wreath::def::columns), [`lem::active`](4_tables/2_wreath.md#4_tables/2_wreath::lem::active) |
| 4·3 | [4_tables/3_chains](4_tables/3_chains.md) | Refine a transitive simple action to a tree with few leaves and bounded branching. | [`lem::large`](4_tables/3_chains.md#4_tables/3_chains::lem::large), [`lem::subspace`](4_tables/3_chains.md#4_tables/3_chains::lem::subspace), [`thm::chain`](4_tables/3_chains.md#4_tables/3_chains::thm::chain) |
| 4·4 | [4_tables/4_match](4_tables/4_match.md) | Recombine simple factors with their actual permutation image in polynomially many requests. | [`lem::one_factor`](4_tables/4_match.md#4_tables/4_match::lem::one_factor), [`lem::listed`](4_tables/4_match.md#4_tables/4_match::lem::listed), [`thm::tables`](4_tables/4_match.md#4_tables/4_match::thm::tables) |
| 5·1 | [5_positions/1_support](5_positions/1_support.md) | Charge a whole-position threshold across orbits of different widths. | [`def::slots`](5_positions/1_support.md#5_positions/1_support::def::slots), [`lem::charge`](5_positions/1_support.md#5_positions/1_support::lem::charge), [`lem::selection`](5_positions/1_support.md#5_positions/1_support::lem::selection), [`lem::residual`](5_positions/1_support.md#5_positions/1_support::lem::residual), [`cor::weighted`](5_positions/1_support.md#5_positions/1_support::cor::weighted) |
| 5·2 | [5_positions/2_lifts](5_positions/2_lifts.md) | Identify the correction algebra and separate commuting lifts. | [`lem::commuting_orbits`](5_positions/2_lifts.md#5_positions/2_lifts::lem::commuting_orbits), [`lem::unit_test`](5_positions/2_lifts.md#5_positions/2_lifts::lem::unit_test), [`lem::commuting_lifts`](5_positions/2_lifts.md#5_positions/2_lifts::lem::commuting_lifts), [`thm::separate`](5_positions/2_lifts.md#5_positions/2_lifts::thm::separate) |
| 5·3 | [5_positions/3_batches](5_positions/3_batches.md) | Align a cyclic span, reuse a child answer and restore exact transport. | [`def::mixed`](5_positions/3_batches.md#5_positions/3_batches::def::mixed), [`lem::entry_coset`](5_positions/3_batches.md#5_positions/3_batches::lem::entry_coset), [`prop::exact`](5_positions/3_batches.md#5_positions/3_batches::prop::exact) |
| 5·4 | [5_positions/4_ordinary](5_positions/4_ordinary.md) | Compute one span coset by enumeration and solve local batches. | [`def::tasks`](5_positions/4_ordinary.md#5_positions/4_ordinary::def::tasks), [`lem::elementary_span`](5_positions/4_ordinary.md#5_positions/4_ordinary::lem::elementary_span), [`lem::equalizer`](5_positions/4_ordinary.md#5_positions/4_ordinary::lem::equalizer), [`thm::local`](5_positions/4_ordinary.md#5_positions/4_ordinary::thm::local) |
| 5·5 | [5_positions/5_frames](5_positions/5_frames.md) | Use vector and dual marks on fixed positions and count the support on the light ones. | [`def::frames`](5_positions/5_frames.md#5_positions/5_frames::def::frames), [`lem::frame_join`](5_positions/5_frames.md#5_positions/5_frames::lem::frame_join), [`lem::fourteen`](5_positions/5_frames.md#5_positions/5_frames::lem::fourteen), [`thm::frame_separation`](5_positions/5_frames.md#5_positions/5_frames::thm::frame_separation), [`def::induced`](5_positions/5_frames.md#5_positions/5_frames::def::induced), [`lem::mobile`](5_positions/5_frames.md#5_positions/5_frames::lem::mobile) |
| 5·6 | [5_positions/6_components](5_positions/6_components.md) | Bound simultaneous simple quotients using dimension and the original field. | [`def::rank`](5_positions/6_components.md#5_positions/6_components::def::rank), [`thm::linear_rank`](5_positions/6_components.md#5_positions/6_components::thm::linear_rank), [`lem::degree`](5_positions/6_components.md#5_positions/6_components::lem::degree), [`thm::field_rank`](5_positions/6_components.md#5_positions/6_components::thm::field_rank) |
| 5·7 | [5_positions/7_movement](5_positions/7_movement.md) | Choose perfect lifts once and retain the multiplicity of the blocks in every module. | [`def::contribution`](5_positions/7_movement.md#5_positions/7_movement::def::contribution), [`lem::movement`](5_positions/7_movement.md#5_positions/7_movement::lem::movement), [`thm::simultaneous`](5_positions/7_movement.md#5_positions/7_movement::thm::simultaneous), [`lem::alternating`](5_positions/7_movement.md#5_positions/7_movement::lem::alternating) |
| 5·8 | [5_positions/8_supplement](5_positions/8_supplement.md) | Estimate the light kernel and the heavy image of the same supplement. | [`lem::supplement`](5_positions/8_supplement.md#5_positions/8_supplement::lem::supplement), [`lem::upper_action`](5_positions/8_supplement.md#5_positions/8_supplement::lem::upper_action), [`lem::light_charge`](5_positions/8_supplement.md#5_positions/8_supplement::lem::light_charge), [`thm::supplement_index`](5_positions/8_supplement.md#5_positions/8_supplement::thm::supplement_index) |
| 5·9 | [5_positions/9_named](5_positions/9_named.md) | Compare cyclic spaces with a joint label and charge dimension in prime-field units. | [`def::named`](5_positions/9_named.md#5_positions/9_named::def::named), [`lem::operations`](5_positions/9_named.md#5_positions/9_named::lem::operations), [`lem::stack`](5_positions/9_named.md#5_positions/9_named::lem::stack), [`def::fiber`](5_positions/9_named.md#5_positions/9_named::def::fiber), [`thm::dimension`](5_positions/9_named.md#5_positions/9_named::thm::dimension) |
| 5·10 | [5_positions/10_kernels](5_positions/10_kernels.md) | Pass to an image while accounting for scalar commutators, eigenvalues and translates. | [`def::image`](5_positions/10_kernels.md#5_positions/10_kernels::def::image), [`lem::commutators`](5_positions/10_kernels.md#5_positions/10_kernels::lem::commutators), [`lem::eigenvalues`](5_positions/10_kernels.md#5_positions/10_kernels::lem::eigenvalues), [`thm::kernel`](5_positions/10_kernels.md#5_positions/10_kernels::thm::kernel) |
| 5·11 | [5_positions/11_rows](5_positions/11_rows.md) | Reuse one comparison per block pair and center identification under the outside kernel. | [`def::batch`](5_positions/11_rows.md#5_positions/11_rows::def::batch), [`lem::corrected`](5_positions/11_rows.md#5_positions/11_rows::lem::corrected), [`def::rows`](5_positions/11_rows.md#5_positions/11_rows::def::rows), [`lem::blocks`](5_positions/11_rows.md#5_positions/11_rows::lem::blocks), [`thm::row`](5_positions/11_rows.md#5_positions/11_rows::thm::row) |
| 5·12 | [5_positions/12_tree](5_positions/12_tree.md) | Charge the number of visits and isolate the comparisons requiring a change of group. | [`def::tree`](5_positions/12_tree.md#5_positions/12_tree::def::tree), [`def::gap`](5_positions/12_tree.md#5_positions/12_tree::def::gap), [`lem::residual`](5_positions/12_tree.md#5_positions/12_tree::lem::residual), [`thm::frame_tree`](5_positions/12_tree.md#5_positions/12_tree::thm::frame_tree) |
| 5·13 | [5_positions/13_products](5_positions/13_products.md) | Replace a subgroup by listed simple images and control the central kernel. | [`def::change`](5_positions/13_products.md#5_positions/13_products::def::change), [`lem::central`](5_positions/13_products.md#5_positions/13_products::lem::central), [`lem::cross`](5_positions/13_products.md#5_positions/13_products::lem::cross), [`thm::product_change`](5_positions/13_products.md#5_positions/13_products::thm::product_change) |
| 5·14 | [5_positions/14_passive](5_positions/14_passive.md) | Prove the terminal transport bound by a fixed number of product changes. | [`def::small`](5_positions/14_passive.md#5_positions/14_passive::def::small), [`lem::sections`](5_positions/14_passive.md#5_positions/14_passive::lem::sections), [`lem::parameters`](5_positions/14_passive.md#5_positions/14_passive::lem::parameters), [`thm::passive`](5_positions/14_passive.md#5_positions/14_passive::thm::passive) |
| 5·15 | [5_positions/15_actions](5_positions/15_actions.md) | Use one action for inherited dimensions and a second for contraction. | [`def::pair`](5_positions/15_actions.md#5_positions/15_actions::def::pair), [`lem::tensor`](5_positions/15_actions.md#5_positions/15_actions::lem::tensor), [`lem::high`](5_positions/15_actions.md#5_positions/15_actions::lem::high), [`lem::split`](5_positions/15_actions.md#5_positions/15_actions::lem::split), [`thm::two`](5_positions/15_actions.md#5_positions/15_actions::thm::two) |
| 5·16 | [5_positions/16_iteration](5_positions/16_iteration.md) | Sum the weighted trees and return complete transporters of cyclic and ordinary subspaces. | [`def::iteration`](5_positions/16_iteration.md#5_positions/16_iteration::def::iteration), [`lem::level`](5_positions/16_iteration.md#5_positions/16_iteration::lem::level), [`lem::count`](5_positions/16_iteration.md#5_positions/16_iteration::lem::count), [`thm::named_transport`](5_positions/16_iteration.md#5_positions/16_iteration::thm::named_transport), [`cor::subspace`](5_positions/16_iteration.md#5_positions/16_iteration::cor::subspace) |
| 6·1 | [6_auxiliary/1_forest](6_auxiliary/1_forest.md) | Bound the total index of all enumerated subgroup changes using one forest. | [`lem::narrow`](6_auxiliary/1_forest.md#6_auxiliary/1_forest::lem::narrow), [`thm::forest`](6_auxiliary/1_forest.md#6_auxiliary/1_forest::thm::forest), [`cor::short`](6_auxiliary/1_forest.md#6_auxiliary/1_forest::cor::short) |
| 6·2 | [6_auxiliary/2_tables](6_auxiliary/2_tables.md) | Solve additional permutation tables, test specified labels and lift algebra units. | [`lem::tables`](6_auxiliary/2_tables.md#6_auxiliary/2_tables::lem::tables), [`def::pair`](6_auxiliary/2_tables.md#6_auxiliary/2_tables::def::pair), [`lem::specified`](6_auxiliary/2_tables.md#6_auxiliary/2_tables::lem::specified), [`lem::lift`](6_auxiliary/2_tables.md#6_auxiliary/2_tables::lem::lift) |
| 6·3 | [6_auxiliary/3_representations](6_auxiliary/3_representations.md) | Distinguish subgroup orbits and realize labels as distinct lines. | [`thm::universal`](6_auxiliary/3_representations.md#6_auxiliary/3_representations::thm::universal), [`cor::labels`](6_auxiliary/3_representations.md#6_auxiliary/3_representations::cor::labels) |
| 6·4 | [6_auxiliary/4_characters](6_auxiliary/4_characters.md) | Split an alternating layer and induce a small representation with prescribed scalars. | [`lem::decomposition`](6_auxiliary/4_characters.md#6_auxiliary/4_characters::lem::decomposition), [`lem::alternating`](6_auxiliary/4_characters.md#6_auxiliary/4_characters::lem::alternating), [`thm::small`](6_auxiliary/4_characters.md#6_auxiliary/4_characters::thm::small) |
| 6·5 | [6_auxiliary/5_encoding](6_auxiliary/5_encoding.md) | Enforce semilinear tensor motions by a common operator domain. | [`def::motion`](6_auxiliary/5_encoding.md#6_auxiliary/5_encoding::def::motion), [`lem::paths`](6_auxiliary/5_encoding.md#6_auxiliary/5_encoding::lem::paths), [`thm::encode`](6_auxiliary/5_encoding.md#6_auxiliary/5_encoding::thm::encode) |
| 6·6 | [6_auxiliary/6_projections](6_auxiliary/6_projections.md) | Maintain both projection conditions inside one algebra with opposite multiplication on the second side. | [`lem::project`](6_auxiliary/6_projections.md#6_auxiliary/6_projections::lem::project), [`lem::cut`](6_auxiliary/6_projections.md#6_auxiliary/6_projections::lem::cut), [`thm::projection`](6_auxiliary/6_projections.md#6_auxiliary/6_projections::thm::projection) |
| 6·7 | [6_auxiliary/7_descent](6_auxiliary/7_descent.md) | Choose a strict split and reduce scalar defects to signs at fixed components. | [`thm::descent`](6_auxiliary/7_descent.md#6_auxiliary/7_descent::thm::descent), [`lem::signs`](6_auxiliary/7_descent.md#6_auxiliary/7_descent::lem::signs), [`thm::rectangle`](6_auxiliary/7_descent.md#6_auxiliary/7_descent::thm::rectangle) |
| 6·8 | [6_auxiliary/8_prescriptions](6_auxiliary/8_prescriptions.md) | Find a small invariant space and force a shared change of basis. | [`lem::escape`](6_auxiliary/8_prescriptions.md#6_auxiliary/8_prescriptions::lem::escape), [`thm::anchor`](6_auxiliary/8_prescriptions.md#6_auxiliary/8_prescriptions::thm::anchor), [`cor::operators`](6_auxiliary/8_prescriptions.md#6_auxiliary/8_prescriptions::cor::operators) |
| 6·9 | [6_auxiliary/9_centers](6_auxiliary/9_centers.md) | Test operator assignments while preserving field motion on the centers. | [`def::centers`](6_auxiliary/9_centers.md#6_auxiliary/9_centers::def::centers), [`thm::moving`](6_auxiliary/9_centers.md#6_auxiliary/9_centers::thm::moving) |
| 6·10 | [6_auxiliary/10_paths](6_auxiliary/10_paths.md) | Check the scalar consistency of paths and isolate the first nonproportional family. | [`lem::edge`](6_auxiliary/10_paths.md#6_auxiliary/10_paths::lem::edge), [`lem::scalar`](6_auxiliary/10_paths.md#6_auxiliary/10_paths::lem::scalar), [`thm::paths`](6_auxiliary/10_paths.md#6_auxiliary/10_paths::thm::paths) |
| 6·11 | [6_auxiliary/11_batches](6_auxiliary/11_batches.md) | Cover a transitive set and compare necessary arrows over each parent. | [`def::cosets`](6_auxiliary/11_batches.md#6_auxiliary/11_batches::def::cosets), [`lem::cover`](6_auxiliary/11_batches.md#6_auxiliary/11_batches::lem::cover), [`lem::convert`](6_auxiliary/11_batches.md#6_auxiliary/11_batches::lem::convert), [`lem::batch`](6_auxiliary/11_batches.md#6_auxiliary/11_batches::lem::batch) |
| 6·12 | [6_auxiliary/12_subfields](6_auxiliary/12_subfields.md) | Test pairs of leaves modulo the second derived subgroup and take the span of their intersection. | [`lem::form`](6_auxiliary/12_subfields.md#6_auxiliary/12_subfields::lem::form), [`lem::pair_closure`](6_auxiliary/12_subfields.md#6_auxiliary/12_subfields::lem::pair_closure), [`thm::subfields`](6_auxiliary/12_subfields.md#6_auxiliary/12_subfields::thm::subfields) |
| 6·13 | [6_auxiliary/13_synchronization](6_auxiliary/13_synchronization.md) | Charge a failed level directly to the incoming dimension or reduce the degree. | [`lem::tree`](6_auxiliary/13_synchronization.md#6_auxiliary/13_synchronization::lem::tree), [`lem::large`](6_auxiliary/13_synchronization.md#6_auxiliary/13_synchronization::lem::large), [`lem::pencils`](6_auxiliary/13_synchronization.md#6_auxiliary/13_synchronization::lem::pencils), [`thm::sync`](6_auxiliary/13_synchronization.md#6_auxiliary/13_synchronization::thm::sync) |
| 6·14 | [6_auxiliary/14_components](6_auxiliary/14_components.md) | Charge only the invariant subspace and transfer the returned conditions to physical pairs. | [`def::requests`](6_auxiliary/14_components.md#6_auxiliary/14_components::def::requests), [`lem::proper`](6_auxiliary/14_components.md#6_auxiliary/14_components::lem::proper), [`lem::return`](6_auxiliary/14_components.md#6_auxiliary/14_components::lem::return), [`thm::component`](6_auxiliary/14_components.md#6_auxiliary/14_components::thm::component) |
| 6·15 | [6_auxiliary/15_layers](6_auxiliary/15_layers.md) | Lift through one quotient with two residual embeddings and a common unit. | [`lem::quotient`](6_auxiliary/15_layers.md#6_auxiliary/15_layers::lem::quotient), [`lem::realize`](6_auxiliary/15_layers.md#6_auxiliary/15_layers::lem::realize), [`thm::layer`](6_auxiliary/15_layers.md#6_auxiliary/15_layers::thm::layer) |
| 6·16 | [6_auxiliary/16_restriction](6_auxiliary/16_restriction.md) | Use the residue test and the layer tests until the first necessary cut. | [`lem::residue`](6_auxiliary/16_restriction.md#6_auxiliary/16_restriction::lem::residue), [`thm::restrict`](6_auxiliary/16_restriction.md#6_auxiliary/16_restriction::thm::restrict) |
| 6·17 | [6_auxiliary/17_recursion](6_auxiliary/17_recursion.md) | Count exact requests, normalization splits and proper continuations together. | [`def::contract`](6_auxiliary/17_recursion.md#6_auxiliary/17_recursion::def::contract), [`lem::count`](6_auxiliary/17_recursion.md#6_auxiliary/17_recursion::lem::count), [`thm::recursion`](6_auxiliary/17_recursion.md#6_auxiliary/17_recursion::thm::recursion) |
| 6·18 | [6_auxiliary/18_algorithm](6_auxiliary/18_algorithm.md) | Transport one subspace by two commuting algebras, then treat tuples with one common correction. | [`thm::vectors`](6_auxiliary/18_algorithm.md#6_auxiliary/18_algorithm::thm::vectors), [`lem::span`](6_auxiliary/18_algorithm.md#6_auxiliary/18_algorithm::lem::span), [`thm::auxiliary`](6_auxiliary/18_algorithm.md#6_auxiliary/18_algorithm::thm::auxiliary), [`cor::ordinary`](6_auxiliary/18_algorithm.md#6_auxiliary/18_algorithm::cor::ordinary) |
| 6·19 | [6_auxiliary/19_light](6_auxiliary/19_light.md) | Control the width of each batch and charge complementary calls under either subspace algorithm. | [`lem::supports`](6_auxiliary/19_light.md#6_auxiliary/19_light::lem::supports), [`def::widths`](6_auxiliary/19_light.md#6_auxiliary/19_light::def::widths), [`lem::choose`](6_auxiliary/19_light.md#6_auxiliary/19_light::lem::choose), [`prop::mixed`](6_auxiliary/19_light.md#6_auxiliary/19_light::prop::mixed), [`thm::light_transport`](6_auxiliary/19_light.md#6_auxiliary/19_light::thm::light_transport) |
| 6·20 | [6_auxiliary/20_scalar](6_auxiliary/20_scalar.md) | Match frames at fixed heavy names and use scalar commutators to detect a perfect subgroup. | [`def::linear_mixed`](6_auxiliary/20_scalar.md#6_auxiliary/20_scalar::def::linear_mixed), [`lem::heavy_span`](6_auxiliary/20_scalar.md#6_auxiliary/20_scalar::lem::heavy_span), [`def::marks`](6_auxiliary/20_scalar.md#6_auxiliary/20_scalar::def::marks), [`lem::rows`](6_auxiliary/20_scalar.md#6_auxiliary/20_scalar::lem::rows), [`lem::detect`](6_auxiliary/20_scalar.md#6_auxiliary/20_scalar::lem::detect), [`thm::scalar`](6_auxiliary/20_scalar.md#6_auxiliary/20_scalar::thm::scalar) |
| 7·1 | [7_vectors/1_slots](7_vectors/1_slots.md) | Split centers and turn elementary chief factors into lines on a fourth tensor power. | [`lem::chief_split`](7_vectors/1_slots.md#7_vectors/1_slots::lem::chief_split), [`prop::simple_slots`](7_vectors/1_slots.md#7_vectors/1_slots::prop::simple_slots), [`lem::isotropic_plane`](7_vectors/1_slots.md#7_vectors/1_slots::lem::isotropic_plane) |
| 7·2 | [7_vectors/2_alternating](7_vectors/2_alternating.md) | Use disjoint five-letter blocks to find a dual line and a family of small quotients. Check the estimate independently by linearization. | [`prop::short`](7_vectors/2_alternating.md#7_vectors/2_alternating::prop::short), [`cor::quotients`](7_vectors/2_alternating.md#7_vectors/2_alternating::cor::quotients), [`lem::second_bound`](7_vectors/2_alternating.md#7_vectors/2_alternating::lem::second_bound) |
| 7·3 | [7_vectors/3_coordinates](7_vectors/3_coordinates.md) | Construct both fourth-power families and lift the actual stabilizer to the required models. | [`lem::labels`](7_vectors/3_coordinates.md#7_vectors/3_coordinates::lem::labels), [`lem::refined`](7_vectors/3_coordinates.md#7_vectors/3_coordinates::lem::refined), [`lem::formal`](7_vectors/3_coordinates.md#7_vectors/3_coordinates::lem::formal), [`prop::initial`](7_vectors/3_coordinates.md#7_vectors/3_coordinates::prop::initial), [`prop::reduce`](7_vectors/3_coordinates.md#7_vectors/3_coordinates::prop::reduce), [`lem::coordinate`](7_vectors/3_coordinates.md#7_vectors/3_coordinates::lem::coordinate) |
| 7·4 | [7_vectors/4_sources](7_vectors/4_sources.md) | Trace the original module to one source and bound all slot weights and indices together. | [`def::source`](7_vectors/4_sources.md#7_vectors/4_sources::def::source), [`lem::inherit`](7_vectors/4_sources.md#7_vectors/4_sources::lem::inherit), [`thm::cost`](7_vectors/4_sources.md#7_vectors/4_sources::thm::cost), [`lem::width_sum`](7_vectors/4_sources.md#7_vectors/4_sources::lem::width_sum), [`lem::weights`](7_vectors/4_sources.md#7_vectors/4_sources::lem::weights) |
| 7·5 | [7_vectors/5_entries](7_vectors/5_entries.md) | Choose an exact entry algorithm and restore both scalar conditions on the original group. | [`def::oracle`](7_vectors/5_entries.md#7_vectors/5_entries::def::oracle), [`prop::entries`](7_vectors/5_entries.md#7_vectors/5_entries::prop::entries), [`prop::mixed`](7_vectors/5_entries.md#7_vectors/5_entries::prop::mixed), [`prop::leaf`](7_vectors/5_entries.md#7_vectors/5_entries::prop::leaf), [`thm::ordinary`](7_vectors/5_entries.md#7_vectors/5_entries::thm::ordinary), [`cor::requests`](7_vectors/5_entries.md#7_vectors/5_entries::cor::requests) |
| 7·6 | [7_vectors/6_affine](7_vectors/6_affine.md) | Compare displacements on a conjugacy orbit and count only the short requests. | [`lem::local_affine`](7_vectors/6_affine.md#7_vectors/6_affine::lem::local_affine), [`def::displacement`](7_vectors/6_affine.md#7_vectors/6_affine::def::displacement), [`lem::conjugates`](7_vectors/6_affine.md#7_vectors/6_affine::lem::conjugates), [`prop::affine_table`](7_vectors/6_affine.md#7_vectors/6_affine::prop::affine_table), [`thm::vector`](7_vectors/6_affine.md#7_vectors/6_affine::thm::vector) |
| 8·1 | [8_restriction/1_tables](8_restriction/1_tables.md) | Rebuild four transporter tables after restricting a correlated coset of pairs. | [`def::arrows`](8_restriction/1_tables.md#8_restriction/1_tables::def::arrows), [`lem::symbols`](8_restriction/1_tables.md#8_restriction/1_tables::lem::symbols), [`lem::images`](8_restriction/1_tables.md#8_restriction/1_tables::lem::images), [`lem::fibers`](8_restriction/1_tables.md#8_restriction/1_tables::lem::fibers), [`def::cover`](8_restriction/1_tables.md#8_restriction/1_tables::def::cover), [`lem::pair`](8_restriction/1_tables.md#8_restriction/1_tables::lem::pair), [`prop::restart`](8_restriction/1_tables.md#8_restriction/1_tables::prop::restart) |
| 9·1 | [9_structure/1_factors](9_structure/1_factors.md) | Determine the separate conjugation constraints and how to repair them. | [`def::layer`](9_structure/1_factors.md#9_structure/1_factors::def::layer), [`lem::maximal`](9_structure/1_factors.md#9_structure/1_factors::lem::maximal), [`lem::joint`](9_structure/1_factors.md#9_structure/1_factors::lem::joint), [`def::individual`](9_structure/1_factors.md#9_structure/1_factors::def::individual), [`lem::individual_tables`](9_structure/1_factors.md#9_structure/1_factors::lem::individual_tables), [`lem::individual_repair`](9_structure/1_factors.md#9_structure/1_factors::lem::individual_repair) |
| 9·2 | [9_structure/2_links](9_structure/2_links.md) | Test diagonal links and propagate a root map through every component. | [`def::links`](9_structure/2_links.md#9_structure/2_links::def::links), [`lem::criterion`](9_structure/2_links.md#9_structure/2_links::lem::criterion), [`def::roots`](9_structure/2_links.md#9_structure/2_links::def::roots), [`lem::root_tables`](9_structure/2_links.md#9_structure/2_links::lem::root_tables), [`lem::propagation`](9_structure/2_links.md#9_structure/2_links::lem::propagation), [`prop::nonabelian`](9_structure/2_links.md#9_structure/2_links::prop::nonabelian) |
| 10·1 | [10_abelian/1_projections](10_abelian/1_projections.md) | Compare common translations and project them to the fixed spaces of the block kernels. | [`def::translations`](10_abelian/1_projections.md#10_abelian/1_projections::def::translations), [`lem::common`](10_abelian/1_projections.md#10_abelian/1_projections::lem::common), [`lem::moving`](10_abelian/1_projections.md#10_abelian/1_projections::lem::moving), [`lem::failure`](10_abelian/1_projections.md#10_abelian/1_projections::lem::failure), [`def::projections`](10_abelian/1_projections.md#10_abelian/1_projections::def::projections), [`lem::separate`](10_abelian/1_projections.md#10_abelian/1_projections::lem::separate), [`prop::abelian`](10_abelian/1_projections.md#10_abelian/1_projections::prop::abelian) |
| 11·1 | [11_bounds/1_local](11_bounds/1_local.md) | Count the work and the requests in each search and over all restarts. | [`def::local`](11_bounds/1_local.md#11_bounds/1_local::def::local), [`prop::localization`](11_bounds/1_local.md#11_bounds/1_local::prop::localization) |
| 11·2 | [11_bounds/2_linear](11_bounds/2_linear.md) | Construct small faithful actions for the linear images needed on chief factors. | [`def::faithful_request`](11_bounds/2_linear.md#11_bounds/2_linear::def::faithful_request), [`lem::actions`](11_bounds/2_linear.md#11_bounds/2_linear::lem::actions), [`lem::layers`](11_bounds/2_linear.md#11_bounds/2_linear::lem::layers), [`lem::central`](11_bounds/2_linear.md#11_bounds/2_linear::lem::central), [`lem::irreducible`](11_bounds/2_linear.md#11_bounds/2_linear::lem::irreducible) |
| 11·3 | [11_bounds/3_small](11_bounds/3_small.md) | Use the square of the log order of a quotient to bound the degrees of faithful requests. | [`def::pair_layer`](11_bounds/3_small.md#11_bounds/3_small::def::pair_layer), [`lem::paired_source`](11_bounds/3_small.md#11_bounds/3_small::lem::paired_source), [`lem::chief`](11_bounds/3_small.md#11_bounds/3_small::lem::chief), [`thm::small`](11_bounds/3_small.md#11_bounds/3_small::thm::small) |
| 11·4 | [11_bounds/4_intersection](11_bounds/4_intersection.md) | Group terminal blocks by parent, bound the recursive degrees and lift to explicit actions. | [`lem::cut`](11_bounds/4_intersection.md#11_bounds/4_intersection::lem::cut), [`lem::candidates`](11_bounds/4_intersection.md#11_bounds/4_intersection::lem::candidates), [`cor::linear_order`](11_bounds/4_intersection.md#11_bounds/4_intersection::cor::linear_order), [`thm::faithful`](11_bounds/4_intersection.md#11_bounds/4_intersection::thm::faithful), [`cor::quotient`](11_bounds/4_intersection.md#11_bounds/4_intersection::cor::quotient), [`cor::explicit`](11_bounds/4_intersection.md#11_bounds/4_intersection::cor::explicit) |
| 12·1 | [12_graph/1_main](12_graph/1_main.md) | Recover both automorphism groups, assemble all isomorphisms and prove the three bounds. | [`lem::root`](12_graph/1_main.md#12_graph/1_main::lem::root), [`lem::copies`](12_graph/1_main.md#12_graph/1_main::lem::copies), [`thm::flags`](12_graph/1_main.md#12_graph/1_main::thm::flags), [`thm::transfer`](12_graph/1_main.md#12_graph/1_main::thm::transfer), [`thm::first`](12_graph/1_main.md#12_graph/1_main::thm::first), [`thm::linear`](12_graph/1_main.md#12_graph/1_main::thm::linear), [`thm::main`](12_graph/1_main.md#12_graph/1_main::thm::main), [`cor::window`](12_graph/1_main.md#12_graph/1_main::cor::window), [`lem::recovery`](12_graph/1_main.md#12_graph/1_main::lem::recovery) |

## Dependencies

Read from bottom to top. An arrow $A\to B$ means that $B$ uses $A$. The diagram omits edges implied by longer paths. The [interactive graph](dependencies.html?graph=1) includes 70 numbered files with 425 mathematical entries and a bibliography with 35 references.

Open the [reader](dependencies.html#overview) to follow the proof file by file or use the [dependency table](dependencies.html#dependencies) to see which files each one uses. The text and formulas work offline. Keep `Paper/` and `Pseudo-Proofs/` side by side for the PDF links.

Start with the [main theorem](dependencies.html#12_graph%2F1_main%3A%3Athm%3A%3Amain), [one restriction](dependencies.html#8_restriction%2F1_tables%3A%3Aprop%3A%3Arestart) or the [scalar comparison](dependencies.html#6_auxiliary%2F20_scalar%3A%3Athm%3A%3Ascalar). Expand the links under a statement to see what it uses and what depends on it.

Press `/` to search by ID (`5·16`), tag (`thm::scalar`), path, printed page (`p. 278`), PDF page (`PDF 289`) or result (`Theorem 1`). The graph distinguishes imports, citations and references within proofs. A link in a file introduction counts only at file level.

For a path from the [earlier edition](https://github.com/xuda-ye-math/Graph-Isomorphism/tree/e7fc1aa5eb2e1f59f4165cc1ca47feee7c6e3ccc/Pseudo-Proofs), enter the full path in the reader, for example `8_height/1_prices.md`. When the file has been replaced, the reader links to the archived text and to related material in this edition. A number alone always selects the current file if one exists.

```mermaid
flowchart BT
    m12_1["12·1  Graph isomorphism"]
    m11_4["11·4  Square-root cut"]
    m11_3["11·3  Quotient order"]
    m11_2["11·2  Linear images"]
    m11_1["11·1  One partition"]
    m10_1["10·1  Common translations"]
    m9_2["9·2  Root maps"]
    m9_1["9·1  Simple factors"]
    m8_1["8·1  One restriction"]
    m7_6["7·6  Affine transport"]
    m7_5["7·5  Ordinary transport"]
    m7_4["7·4  Permutation sources"]
    m7_3["7·3  Coordinate groups"]
    m7_2["7·2  Alternating modules"]
    m7_1["7·1  Tensor coordinates"]
    m6_20["6·20  Scalar transport"]
    m6_19["6·19  Mixed batches"]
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
    m5_16["5·16  Iteration"]
    m5_15["5·15  Two actions"]
    m5_14["5·14  Small sections"]
    m5_13["5·13  Changing products"]
    m5_12["5·12  Frame trees"]
    m5_11["5·11  Frame rows"]
    m5_10["5·10  Central kernels"]
    m5_9["5·9  Named positions"]
    m5_8["5·8  Heavy and light"]
    m5_7["5·7  Weighted movement"]
    m5_6["5·6  Simple quotients"]
    m5_5["5·5  Short frames"]
    m5_4["5·4  One subspace"]
    m5_3["5·3  Batch tables"]
    m5_2["5·2  Separation of lifts"]
    m5_1["5·1  Support and index"]
    m4_4["4·4  Table matching"]
    m4_3["4·3  Coset chains"]
    m4_2["4·2  Primitive layers"]
    m4_1["4·1  Sparse labels"]
    m3_8["3·8  Orthogonal groups"]
    m3_7["3·7  Tensor powers"]
    m3_6["3·6  Restriction"]
    m3_5["3·5  Dual coordinates"]
    m3_4["3·4  Affine reductions"]
    m3_3["3·3  Linear models"]
    m3_2["3·2  Solvable transport"]
    m3_1["3·1  Finite algebras"]
    m2_5["2·5  Compact actions"]
    m2_4["2·4  Subgroup chains"]
    m2_3["2·3  Short products"]
    m2_2["2·2  Simple sections"]
    m2_1["2·1  Groups and cosets"]
    m1_2["1·2  Bit costs"]
    m1_1["1·1  Graph words"]
    R["R  Sources"]
    m11_4 --> m12_1
    m11_3 --> m11_4
    m11_1 --> m11_4
    m11_2 --> m11_3
    m7_6 --> m11_3
    m4_4 --> m11_2
    m10_1 --> m11_1
    m9_2 --> m11_1
    m8_1 --> m10_1
    m7_6 --> m10_1
    m9_1 --> m9_2
    m8_1 --> m9_1
    m4_4 --> m9_1
    m2_1 --> m8_1
    m7_5 --> m7_6
    m7_4 --> m7_5
    m4_4 --> m7_5
    m7_3 --> m7_4
    m7_2 --> m7_3
    m7_1 --> m7_3
    m6_20 --> m7_3
    m3_8 --> m7_3
    m5_3 --> m7_2
    m3_1 --> m7_1
    m2_3 --> m7_1
    m6_19 --> m6_20
    m5_16 --> m6_20
    m6_18 --> m6_19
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
    m2_4 --> m6_4
    m3_1 --> m6_3
    m2_2 --> m6_3
    m5_4 --> m6_2
    m2_2 --> m6_1
    m5_15 --> m5_16
    m5_14 --> m5_15
    m5_13 --> m5_14
    m5_12 --> m5_13
    m5_8 --> m5_13
    m5_11 --> m5_12
    m5_10 --> m5_11
    m5_9 --> m5_10
    m5_5 --> m5_9
    m5_3 --> m5_9
    m3_4 --> m5_9
    m5_7 --> m5_8
    m5_6 --> m5_7
    m5_5 --> m5_7
    m3_1 --> m5_6
    m2_5 --> m5_6
    m5_2 --> m5_5
    m3_3 --> m5_5
    m5_3 --> m5_4
    m5_2 --> m5_3
    m4_1 --> m5_3
    m3_2 --> m5_3
    m5_1 --> m5_2
    m3_1 --> m5_2
    m2_3 --> m5_1
    m4_3 --> m4_4
    m4_2 --> m4_4
    m3_3 --> m4_3
    m4_1 --> m4_2
    m2_3 --> m4_2
    m2_1 --> m4_1
    m3_7 --> m3_8
    m3_6 --> m3_7
    m3_5 --> m3_6
    m3_3 --> m3_5
    m3_2 --> m3_4
    m3_1 --> m3_3
    m2_5 --> m3_3
    m3_1 --> m3_2
    m2_1 --> m3_2
    m2_3 --> m2_5
    m2_2 --> m2_4
    m2_2 --> m2_3
    m1_2 --> m2_3
    m2_1 --> m2_2
    m1_1 --> m2_1
    R --> m2_1
    m1_1 --> m1_2
```
