# Graph Isomorphism at Bounded Maximum Degree is FPT

**Xuda Ye, Deming Chu and Guang Lin**

[Theorem](12_graph/1_main.md#12_graph/1_main::thm::main) · [Classification](1_model/1_target.md#1_model/1_target::as::classification) · [Reading order](#reading-order) · [File overview](#file-overview) · [Dependencies](#dependencies) · [Lean comparison](#lean-comparison)

## The conditional theorem

Assume the [covering direction of the classification of finite simple groups](1_model/1_target.md#1_model/1_target::as::classification). There is a single deterministic bit program and there are absolute natural numbers $a,b$ such that for every pair of simple undirected graphs of order $n$ and maximum degree at most $d$ the program decides isomorphism and supplies an isomorphism on success within

$$
       T(n,d)\le 2^{a d}(n+2)^b
               =2^{O(d)}(n+2)^{O(1)} .
$$

The program reads two adjacency lists in arbitrary row-entry order. It measures their maximum row length $\delta$. The same program and constants work at $\delta$ and at every promised upper bound $d\ge\delta$, including zero. The charge includes reading the input, every transition and the entire output. All logarithms are binary.

The [complete mathematical theorem](12_graph/1_main.md#12_graph/1_main::thm::linear) also returns generators of **both full automorphism groups** on every input. In the positive case a witness $\sigma$ gives the full set of matches $\operatorname{Aut}(G)\sigma=\sigma\operatorname{Aut}(H)$ in right-action order. The [projection](1_model/2_machine.md#1_model/2_machine::lem::project) produces the exact shorter answer expected by the existing decision interface. Its decoder consumes the entire word.

| Milestone | Status in Lean | Scope |
| --- | :---: | --- |
| [M1](../Isomorphism/FPT.lean) | 🟡 | Conditional uniform FPT with a computable positive degree factor. |
| [M2](../Isomorphism/Quartic/OfCFSG.lean) | 🟡 | Conditional $2^{a d^4}(n+2)^b$ for the decision and witness word. |
| [M3](../Isomorphism/Enumeration/OfCFSG.lean) | 🟡 | [Decision and witness](12_graph/1_main.md#12_graph/1_main::thm::enumeration_witness) at the enumeration bound under `GI.CFSG`. Both formulations share one program and one pair of exponents. |
| [M4](../Isomorphism/SingleExponential/OfCFSG.lean) | 🟡 | [Decision and witness](12_graph/1_main.md#12_graph/1_main::thm::main) under `GI.CFSG` at $2^{ad}(n+2)^b$. The promised and measured bounds hold for the same program and exponents. |
| [Complete output](12_graph/1_main.md#12_graph/1_main::thm::linear) | 🩶 | The two generating lists require a separate output specification and a verification of their construction. |

## Reading order

The [enumeration argument](12_graph/1_main.md#12_graph/1_main::thm::first) uses a direct permutation scan. The single-exponential proof replaces that scan by a subspace calculation and retains the same graph reduction. The outline arranges the material by dependency. Its twelve chapters use the same paths as the public outline. The [conditional theorem](12_graph/1_main.md#12_graph/1_main::thm::main) gives the precise scope of the formalization.

| Files in dependency order | Work on the single-exponential path |
| --- | --- |
| [1·1](1_model/1_target.md)–[1·2](1_model/2_machine.md) | Fix the two reply formats, the classification premise, the integer budget and the cost of a call. |
| [2·1](2_groups/1_presentations.md)–[2·5](2_groups/5_compact.md) | Work on permutation covers, construct full cosets and bound short faithful actions. |
| [3·1](3_algebra/1_fields.md)–[3·4](3_algebra/4_affine.md) | Compute with explicit modules and fields, simple groups and affine actions. |
| [4·1](4_tables/1_labels.md)–[4·4](4_tables/4_match.md) | Reduce a compatible table while bounding separately the number and length of the requests. |
| [5·1](5_positions/1_support.md)–[5·4](5_positions/4_ordinary.md) | Compare positions in batches, separating local choices from recursive continuations. |
| [6·1](6_auxiliary/1_forest.md)–[6·18](6_auxiliary/18_algorithm.md#6_auxiliary/18_algorithm::lem::span) | Retain a forest across restrictions, lift the two corrections and solve one subspace comparison. |
| [6·19](6_auxiliary/19_light.md#6_auxiliary/19_light::prop::mixed) | Combine all translates before calling the complement. Use the linear choice for the local exponent. |
| [7·1](7_vectors/1_slots.md)–[7·6](7_vectors/6_affine.md) | Retain the original permutation source, use the initial coordinates and return to the genuine action. Apply [the linear corollary](7_vectors/5_entries.md#7_vectors/5_entries::cor::linear) for the local cost. |
| [8·1](8_height/1_prices.md)–[8·3](8_height/3_closure.md) | Define the height, prove descent and construct the residual series. |
| [9·1](9_structure/1_matching.md)–[9·4](9_structure/4_common.md) | Preserve correlations while treating nonabelian layers and pure diagonal factors. |
| [10·1](10_abelian/1_equations.md)–[10·3](10_abelian/3_preliminary.md) | Reduce affine discrepancies and handle the elementary layers. |
| [11·1](11_bounds/1_tasks.md)–[11·4](11_bounds/4_intersection.md) | Sum the work over the actual recursion tree. Recompress every request before descent. |
| [12·1](12_graph/1_main.md) | Compare rooted components, recover the two groups, install the ordinary solver and normalize the running time. |

The ordered-list extension in 6·18, the light-position specialization after [mixed transport](6_auxiliary/19_light.md#6_auxiliary/19_light::prop::mixed), refined coordinates and the squared-logarithm estimates remain available for comparison.

## Where the degree enters

For the internal degree $D=\max(5,\delta)$ put $r_D=\lceil\log(D+2)\rceil$. A record of length polynomial in $2^{r_D^2}N$ fits the [local allowance](2_groups/3_services.md#2_groups/3_services::lem::short_price). Counting one recursive call per element of such a record could still spoil the bound. Three arguments keep these quantities separate.

1. **One batch.** On $t$ faithful letters the [span algorithm](6_auxiliary/18_algorithm.md#6_auxiliary/18_algorithm::lem::span) costs $2^{O(t)}N^{O(1)}$. [Mixed transport](6_auxiliary/19_light.md#6_auxiliary/19_light::prop::mixed) merges the successes into a single coset before continuing and separately charges the local arrays.
2. **One table.** In a leaf of dimension $m$ use $u=\max(D,\lceil\sqrt{\lceil\log m\rceil}\rceil)$. If $u>D$, the extra exponent $u$ is $O(1+\log m)$. Thus [entries](7_vectors/5_entries.md#7_vectors/5_entries::prop::entries) pay a fixed polynomial in $m+2$ for the increase. [Ordinary transport](7_vectors/5_entries.md#7_vectors/5_entries::thm::ordinary) bounds the total number of tables by a polynomial in the original dimension.
3. **One tree.** For a parent of degree $s$, [faithful descent](11_bounds/4_intersection.md#11_bounds/4_intersection::thm::faithful) recurses only when $v^4\le s^3$ for the proposed child degree $v$. The sums of logarithmic degrees along a path are geometric. Multiply the polynomial number of visits by the local cost once.

The [graph transfer](12_graph/1_main.md#12_graph/1_main::thm::transfer) then costs $2^{O(r_D^2+D)}(n+2)^{O(1)}$. The [degree conversion](1_model/1_target.md#1_model/1_target::lem::padding) incurs at most $5$ extra units of the integer exponent before multiplication by $a$. [Normalization](1_model/2_machine.md#1_model/2_machine::lem::normalize) absorbs absolute coefficients into the polynomial.

## Lean comparison

The decision and witness theorem has one mathematical premise, [`GI.CFSG`](../GITheory/FPT/Classification.lean). Its [nine alternatives](1_model/1_target.md#1_model/1_target::def::models) specify group models only. The [expansion audit](../Verification/CFSGAudit.lean) spells out the local definitions. The algorithm receives no classification witness, group order estimate, recognition algorithm or complexity bound.

The following correspondences trace the single-exponential result from the words supplied by the caller to the component comparisons that determine the running time.

| Topic | Lean evidence | Scope of the correspondence |
| --- | --- | --- |
| Degree and words | [Budget](../GIModel/SingleExponential.lean), [normalization](../Isomorphism/SingleExponential/Budget.lean) | The charge includes input and output. The factor for padding the degree to five is at most $2^{5a}$. |
| Program and cost | [Interpreter](../GIModel/Program.lean), [row equivalence](../Isomorphism/SingleExponential/Evaluator.lean) | For each fixed program and pair of exponents, the [two specifications](1_model/2_machine.md#1_model/2_machine::lem::rows) agree. Fuel and the charge for the complete run are checked separately. |
| Group estimates | [Factor cases](../GITheory/FPT/Factors.lean), [height](../GITheory/FPT/Height.lean) | The [finite presentation bound](1_model/1_target.md#1_model/1_target::lem::sporadic) takes an absolute maximum over the 26 sporadic presentations. |
| Short domains | [Scale comparisons](../GITheory/Bound/SingleExponential/Scale.lean), [bit program](../GIMachine/Window/SingleExponential/Price.lean) | The [short-domain estimate](2_groups/3_services.md#2_groups/3_services::lem::short_price) is charged locally. A large record need not produce as many recursive requests as it has entries. |
| Components | [Synchronization](../Verification/SingleExponentialSynchronizationAudit.lean), [installation](../Isomorphism/SingleExponential/Projection/Installed.lean) | The [pair construction](6_auxiliary/12_subfields.md#6_auxiliary/12_subfields::lem::pair_closure) retains correlations. The [padded estimate](6_auxiliary/14_components.md#6_auxiliary/14_components::lem::padded) charges every field choice to the original allowance. |
| Ordinary transport | [Subspace calculation](../Verification/SingleExponentialSpanAudit.lean), [mixed transport](../Verification/SingleExponentialMixedAudit.lean), [ordinary transport](../Verification/SingleExponentialOrdinaryAudit.lean) | The local solver is installed before the graph reduction. Its cost is charged once per local job. |
| Graph controller | [Graph program](../Isomorphism/SingleExponential/Controller.lean), [instances](../Verification/SingleExponentialInstancesAudit.lean) | The Lean machine targets the [witness](1_model/1_target.md#1_model/1_target::def::witness) interface directly. The outline also constructs the [complete answer](1_model/1_target.md#1_model/1_target::def::uniform). |

The [correspondence table](../Verification/pp.tsv) is a selective index. Its rows refer to individual statements in this outline. An unmapped statement may involve a different algorithm or a stronger output format. For the scope of the formal result, read [the joint theorem](../Isomorphism/SingleExponential/OfCFSG.lean) and [its independent expansion](../Verification/SingleExponentialOfCFSGAudit.lean).

The [references](references.md) are mathematical sources. Every cited result needed in Lean must be proved, obtained from a checked library, or replaced by a checked sufficient statement. In particular, the family identifications, outer automorphism estimates and string algorithm are not fields of the classification premise. A link in the [inventory](../Verification/pp.tsv) indicates related code. Its scope and its cost column determine what it covers. The [M2 evidence](../../Lean-M2/Verification/M2/README.md) belongs to the earlier snapshot.

## File overview

The table lists all numbered modules in dependency order. The reading order above selects the M4 route. Neutral nodes in the static diagram contain only material for the other routes.

| ID | File | Role | Key tags |
|:--|:--|:--|:--|
| R | [references](references.md) | Locate the mathematical inputs and the precise finite presentations. | [`ref::TauCeti`](references.md#references::ref::TauCeti), [`ref::Babai`](references.md#references::ref::Babai), [`ref::Helfgott`](references.md#references::ref::Helfgott), [`ref::KL`](references.md#references::ref::KL) |
| 1·1 | [1_model/1_target](1_model/1_target.md) | Specify the classification hypothesis, the two result formats and the uniform integer bound. | [`def::rate`](1_model/1_target.md#1_model/1_target::def::rate), [`def::uniform`](1_model/1_target.md#1_model/1_target::def::uniform), [`def::witness`](1_model/1_target.md#1_model/1_target::def::witness), [`def::models`](1_model/1_target.md#1_model/1_target::def::models), [`as::classification`](1_model/1_target.md#1_model/1_target::as::classification) |
| 1·2 | [1_model/2_machine](1_model/2_machine.md) | Relate the measured and promised degrees, project the reply and charge complete executions. | [`lem::rows`](1_model/2_machine.md#1_model/2_machine::lem::rows), [`lem::project`](1_model/2_machine.md#1_model/2_machine::lem::project), [`lem::normalize`](1_model/2_machine.md#1_model/2_machine::lem::normalize), [`def::dialogue`](1_model/2_machine.md#1_model/2_machine::def::dialogue), [`lem::substitution`](1_model/2_machine.md#1_model/2_machine::lem::substitution), [`lem::realization`](1_model/2_machine.md#1_model/2_machine::lem::realization) |
| 2·1 | [2_groups/1_presentations](2_groups/1_presentations.md) | Retain complete cosets on covers and derive the cubic string bound used here. | [`def::composition`](2_groups/1_presentations.md#2_groups/1_presentations::def::composition), [`lem::cosets`](2_groups/1_presentations.md#2_groups/1_presentations::lem::cosets), [`lem::binary`](2_groups/1_presentations.md#2_groups/1_presentations::lem::binary), [`cor::cubic_strings`](2_groups/1_presentations.md#2_groups/1_presentations::cor::cubic_strings) |
| 2·2 | [2_groups/2_sections](2_groups/2_sections.md) | Control linked simple factors and small sets of point tests. | [`lem::diagonals`](2_groups/2_sections.md#2_groups/2_sections::lem::diagonals), [`thm::short_points`](2_groups/2_sections.md#2_groups/2_sections::thm::short_points), [`lem::primitive`](2_groups/2_sections.md#2_groups/2_sections::lem::primitive), [`thm::cubic`](2_groups/2_sections.md#2_groups/2_sections::thm::cubic) |
| 2·3 | [2_groups/3_services](2_groups/3_services.md) | Separate the count of requests, the size of their records and the cost of local enumeration. | [`def::sizes`](2_groups/3_services.md#2_groups/3_services::def::sizes), [`lem::enumeration_price`](2_groups/3_services.md#2_groups/3_services::lem::enumeration_price), [`lem::rates`](2_groups/3_services.md#2_groups/3_services::lem::rates), [`lem::basic`](2_groups/3_services.md#2_groups/3_services::lem::basic) |
| 2·4 | [2_groups/4_mass](2_groups/4_mass.md) | Bound the total number of strict subgroup changes on a fixed letter set. | [`def::mass`](2_groups/4_mass.md#2_groups/4_mass::def::mass), [`lem::size`](2_groups/4_mass.md#2_groups/4_mass::lem::size) |
| 2·5 | [2_groups/5_compact](2_groups/5_compact.md) | Build small faithful actions for automorphisms and translated coordinates. | [`lem::orbit_product`](2_groups/5_compact.md#2_groups/5_compact::lem::orbit_product), [`def::compact`](2_groups/5_compact.md#2_groups/5_compact::def::compact), [`lem::small_action`](2_groups/5_compact.md#2_groups/5_compact::lem::small_action), [`lem::translated`](2_groups/5_compact.md#2_groups/5_compact::lem::translated) |
| 3·1 | [3_algebra/1_fields](3_algebra/1_fields.md) | Compute over finite fields, split algebras and produce module isomorphisms. | [`lem::radical`](3_algebra/1_fields.md#3_algebra/1_fields::lem::radical), [`lem::module_isomorphism`](3_algebra/1_fields.md#3_algebra/1_fields::lem::module_isomorphism), [`thm::field_cost`](3_algebra/1_fields.md#3_algebra/1_fields::thm::field_cost) |
| 3·2 | [3_algebra/2_solvable](3_algebra/2_solvable.md) | Compute scalar preimages and solve transport for solvable groups. | [`lem::scalar_preimage`](3_algebra/2_solvable.md#3_algebra/2_solvable::lem::scalar_preimage), [`lem::line`](3_algebra/2_solvable.md#3_algebra/2_solvable::lem::line), [`thm::solvable_cost`](3_algebra/2_solvable.md#3_algebra/2_solvable::thm::solvable_cost) |
| 3·3 | [3_algebra/3_models](3_algebra/3_models.md) | List a small linear cover or certify a small group, and find commuting blocks. | [`def::classical`](3_algebra/3_models.md#3_algebra/3_models::def::classical), [`lem::families`](3_algebra/3_models.md#3_algebra/3_models::lem::families), [`lem::hyperbolic`](3_algebra/3_models.md#3_algebra/3_models::lem::hyperbolic), [`prop::models`](3_algebra/3_models.md#3_algebra/3_models::prop::models) |
| 3·4 | [3_algebra/4_affine](3_algebra/4_affine.md) | Project affine actions to simple modules and handle a listed image with its solvable kernel. | [`lem::simple_quotients`](3_algebra/4_affine.md#3_algebra/4_affine::lem::simple_quotients), [`lem::translation_kernel`](3_algebra/4_affine.md#3_algebra/4_affine::lem::translation_kernel), [`lem::unique_minimal`](3_algebra/4_affine.md#3_algebra/4_affine::lem::unique_minimal) |
| 3·5 | [3_algebra/5_linear](3_algebra/5_linear.md) | Lift inner actions, descend rational fixed spaces and find a dual orbit in special linear type. | [`def::dual`](3_algebra/5_linear.md#3_algebra/5_linear::def::dual), [`lem::linearize`](3_algebra/5_linear.md#3_algebra/5_linear::lem::linearize), [`lem::rational`](3_algebra/5_linear.md#3_algebra/5_linear::lem::rational), [`thm::special_linear`](3_algebra/5_linear.md#3_algebra/5_linear::thm::special_linear) |
| 3·6 | [3_algebra/6_unitary](3_algebra/6_unitary.md) | Expose a full matrix algebra on a central character space in unitary and symplectic type. | [`lem::parameters`](3_algebra/6_unitary.md#3_algebra/6_unitary::lem::parameters), [`def::twisted`](3_algebra/6_unitary.md#3_algebra/6_unitary::def::twisted), [`lem::matrix`](3_algebra/6_unitary.md#3_algebra/6_unitary::lem::matrix), [`lem::descent`](3_algebra/6_unitary.md#3_algebra/6_unitary::lem::descent) |
| 3·7 | [3_algebra/7_symplectic](3_algebra/7_symplectic.md) | Embed a tensor power in a small permutation module before taking duals. | [`lem::powers`](3_algebra/7_symplectic.md#3_algebra/7_symplectic::lem::powers), [`lem::embed`](3_algebra/7_symplectic.md#3_algebra/7_symplectic::lem::embed), [`thm::families`](3_algebra/7_symplectic.md#3_algebra/7_symplectic::thm::families) |
| 3·8 | [3_algebra/8_orthogonal](3_algebra/8_orthogonal.md) | Lift an additive subgroup over the input field and assemble all four families. | [`lem::elementary`](3_algebra/8_orthogonal.md#3_algebra/8_orthogonal::lem::elementary), [`lem::lift`](3_algebra/8_orthogonal.md#3_algebra/8_orthogonal::lem::lift), [`thm::orthogonal`](3_algebra/8_orthogonal.md#3_algebra/8_orthogonal::thm::orthogonal), [`cor::fourth`](3_algebra/8_orthogonal.md#3_algebra/8_orthogonal::cor::fourth) |
| 4·1 | [4_tables/1_labels](4_tables/1_labels.md) | Match restrictions of cosets by grouping and splitting rows. | [`lem::split`](4_tables/1_labels.md#4_tables/1_labels::lem::split), [`thm::sparse`](4_tables/1_labels.md#4_tables/1_labels::thm::sparse), [`lem::subsets`](4_tables/1_labels.md#4_tables/1_labels::lem::subsets) |
| 4·2 | [4_tables/2_wreath](4_tables/2_wreath.md) | Control the primitive factors in a table and find the active alternating or listed columns. | [`lem::fixed`](4_tables/2_wreath.md#4_tables/2_wreath::lem::fixed), [`lem::support`](4_tables/2_wreath.md#4_tables/2_wreath::lem::support), [`def::columns`](4_tables/2_wreath.md#4_tables/2_wreath::def::columns), [`lem::active`](4_tables/2_wreath.md#4_tables/2_wreath::lem::active) |
| 4·3 | [4_tables/3_chains](4_tables/3_chains.md) | Refine a transitive simple action to a tree with few leaves and bounded branching. | [`lem::large`](4_tables/3_chains.md#4_tables/3_chains::lem::large), [`lem::subspace`](4_tables/3_chains.md#4_tables/3_chains::lem::subspace), [`thm::chain`](4_tables/3_chains.md#4_tables/3_chains::thm::chain) |
| 4·4 | [4_tables/4_match](4_tables/4_match.md) | Recombine simple factors with their actual permutation image in polynomially many requests. | [`lem::one_factor`](4_tables/4_match.md#4_tables/4_match::lem::one_factor), [`lem::listed`](4_tables/4_match.md#4_tables/4_match::lem::listed), [`thm::tables`](4_tables/4_match.md#4_tables/4_match::thm::tables) |
| 5·1 | [5_positions/1_support](5_positions/1_support.md) | Charge a whole-position threshold across orbits of different widths. | [`def::slots`](5_positions/1_support.md#5_positions/1_support::def::slots), [`lem::charge`](5_positions/1_support.md#5_positions/1_support::lem::charge), [`lem::selection`](5_positions/1_support.md#5_positions/1_support::lem::selection), [`lem::residual`](5_positions/1_support.md#5_positions/1_support::lem::residual), [`cor::weighted`](5_positions/1_support.md#5_positions/1_support::cor::weighted) |
| 5·2 | [5_positions/2_lifts](5_positions/2_lifts.md) | Identify the correction algebra and separate commuting lifts. | [`lem::commuting_orbits`](5_positions/2_lifts.md#5_positions/2_lifts::lem::commuting_orbits), [`lem::unit_test`](5_positions/2_lifts.md#5_positions/2_lifts::lem::unit_test), [`lem::commuting_lifts`](5_positions/2_lifts.md#5_positions/2_lifts::lem::commuting_lifts), [`thm::separate`](5_positions/2_lifts.md#5_positions/2_lifts::thm::separate) |
| 5·3 | [5_positions/3_batches](5_positions/3_batches.md) | Align a cyclic span, reuse a child answer and restore exact transport. | [`def::mixed`](5_positions/3_batches.md#5_positions/3_batches::def::mixed), [`lem::entry_coset`](5_positions/3_batches.md#5_positions/3_batches::lem::entry_coset), [`prop::exact`](5_positions/3_batches.md#5_positions/3_batches::prop::exact) |
| 5·4 | [5_positions/4_ordinary](5_positions/4_ordinary.md) | Compute one span coset by enumeration and solve local batches. | [`def::tasks`](5_positions/4_ordinary.md#5_positions/4_ordinary::def::tasks), [`lem::elementary_span`](5_positions/4_ordinary.md#5_positions/4_ordinary::lem::elementary_span), [`lem::equalizer`](5_positions/4_ordinary.md#5_positions/4_ordinary::lem::equalizer) |
| 5·5 | [5_positions/5_frames](5_positions/5_frames.md) | Detect a simple quotient with at most fourteen vectors and construct the join for moving positions. | [`def::frames`](5_positions/5_frames.md#5_positions/5_frames::def::frames), [`lem::fourteen`](5_positions/5_frames.md#5_positions/5_frames::lem::fourteen), [`thm::frame_separation`](5_positions/5_frames.md#5_positions/5_frames::thm::frame_separation), [`def::induced`](5_positions/5_frames.md#5_positions/5_frames::def::induced), [`lem::mobile`](5_positions/5_frames.md#5_positions/5_frames::lem::mobile) |
| 5·6 | [5_positions/6_components](5_positions/6_components.md) | Bound simultaneous simple quotients using dimension and the original field. | [`def::rank`](5_positions/6_components.md#5_positions/6_components::def::rank), [`thm::linear_rank`](5_positions/6_components.md#5_positions/6_components::thm::linear_rank), [`lem::degree`](5_positions/6_components.md#5_positions/6_components::lem::degree), [`thm::field_rank`](5_positions/6_components.md#5_positions/6_components::thm::field_rank) |
| 5·7 | [5_positions/7_movement](5_positions/7_movement.md) | Lift perfect groups with simultaneous bounds on movement and weighted movement. | [`def::contribution`](5_positions/7_movement.md#5_positions/7_movement::def::contribution), [`lem::two_generators`](5_positions/7_movement.md#5_positions/7_movement::lem::two_generators), [`thm::simultaneous`](5_positions/7_movement.md#5_positions/7_movement::thm::simultaneous), [`lem::alternating`](5_positions/7_movement.md#5_positions/7_movement::lem::alternating) |
| 5·8 | [5_positions/8_supplement](5_positions/8_supplement.md) | Control the index remaining after small perfect actions on fixed or moving positions. | [`lem::fixed`](5_positions/8_supplement.md#5_positions/8_supplement::lem::fixed), [`lem::localize`](5_positions/8_supplement.md#5_positions/8_supplement::lem::localize), [`lem::moving`](5_positions/8_supplement.md#5_positions/8_supplement::lem::moving), [`thm::supplement_index`](5_positions/8_supplement.md#5_positions/8_supplement::thm::supplement_index) |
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
| 6·19 | [6_auxiliary/19_light](6_auxiliary/19_light.md) | Control the batch width and complementary calls through the mixed transport proposition. | [`def::widths`](6_auxiliary/19_light.md#6_auxiliary/19_light::def::widths), [`lem::choose`](6_auxiliary/19_light.md#6_auxiliary/19_light::lem::choose), [`prop::mixed`](6_auxiliary/19_light.md#6_auxiliary/19_light::prop::mixed) |
| 6·20 | [6_auxiliary/20_scalar](6_auxiliary/20_scalar.md) | Name heavy positions once, cover movement by marks and restore the actual line transporter. | [`def::linear_mixed`](6_auxiliary/20_scalar.md#6_auxiliary/20_scalar::def::linear_mixed), [`lem::heavy_span`](6_auxiliary/20_scalar.md#6_auxiliary/20_scalar::lem::heavy_span), [`def::marks`](6_auxiliary/20_scalar.md#6_auxiliary/20_scalar::def::marks), [`lem::rows`](6_auxiliary/20_scalar.md#6_auxiliary/20_scalar::lem::rows), [`lem::detect`](6_auxiliary/20_scalar.md#6_auxiliary/20_scalar::lem::detect), [`thm::scalar`](6_auxiliary/20_scalar.md#6_auxiliary/20_scalar::thm::scalar) |
| 7·1 | [7_vectors/1_slots](7_vectors/1_slots.md) | Split centers and turn elementary chief factors into lines on a fourth tensor power. | [`lem::chief_split`](7_vectors/1_slots.md#7_vectors/1_slots::lem::chief_split), [`prop::simple_slots`](7_vectors/1_slots.md#7_vectors/1_slots::prop::simple_slots), [`lem::isotropic_plane`](7_vectors/1_slots.md#7_vectors/1_slots::lem::isotropic_plane) |
| 7·2 | [7_vectors/2_alternating](7_vectors/2_alternating.md) | Use disjoint five-letter blocks to find a dual line and a family of small quotients. Check the estimate independently by linearization. | [`prop::short`](7_vectors/2_alternating.md#7_vectors/2_alternating::prop::short), [`cor::quotients`](7_vectors/2_alternating.md#7_vectors/2_alternating::cor::quotients) |
| 7·3 | [7_vectors/3_coordinates](7_vectors/3_coordinates.md) | Construct both fourth-power families and lift the actual stabilizer to the required models. | [`lem::labels`](7_vectors/3_coordinates.md#7_vectors/3_coordinates::lem::labels), [`lem::formal`](7_vectors/3_coordinates.md#7_vectors/3_coordinates::lem::formal), [`prop::initial`](7_vectors/3_coordinates.md#7_vectors/3_coordinates::prop::initial) |
| 7·4 | [7_vectors/4_sources](7_vectors/4_sources.md) | Trace the original module to one source and bound all slot weights and indices together. | [`def::source`](7_vectors/4_sources.md#7_vectors/4_sources::def::source), [`lem::inherit`](7_vectors/4_sources.md#7_vectors/4_sources::lem::inherit), [`thm::cost`](7_vectors/4_sources.md#7_vectors/4_sources::thm::cost), [`lem::width_sum`](7_vectors/4_sources.md#7_vectors/4_sources::lem::width_sum) |
| 7·5 | [7_vectors/5_entries](7_vectors/5_entries.md) | Install either span solver in the initial coordinates, retaining polynomially many requests. | [`def::oracle`](7_vectors/5_entries.md#7_vectors/5_entries::def::oracle), [`prop::entries`](7_vectors/5_entries.md#7_vectors/5_entries::prop::entries), [`prop::leaf`](7_vectors/5_entries.md#7_vectors/5_entries::prop::leaf), [`thm::ordinary`](7_vectors/5_entries.md#7_vectors/5_entries::thm::ordinary), [`cor::enumeration`](7_vectors/5_entries.md#7_vectors/5_entries::cor::enumeration), [`cor::linear`](7_vectors/5_entries.md#7_vectors/5_entries::cor::linear) |
| 7·6 | [7_vectors/6_affine](7_vectors/6_affine.md) | Compare displacements on a conjugacy orbit and count only the short requests. | [`lem::local_affine`](7_vectors/6_affine.md#7_vectors/6_affine::lem::local_affine), [`def::displacement`](7_vectors/6_affine.md#7_vectors/6_affine::def::displacement), [`lem::conjugates`](7_vectors/6_affine.md#7_vectors/6_affine::lem::conjugates), [`prop::affine_table`](7_vectors/6_affine.md#7_vectors/6_affine::prop::affine_table), [`thm::vector`](7_vectors/6_affine.md#7_vectors/6_affine::thm::vector) |
| 8·1 | [8_height/1_prices](8_height/1_prices.md) | Define integer prices, the two action conditions and the inductive range. | [`def::price`](8_height/1_prices.md#8_height/1_prices::def::price), [`lem::dyadic`](8_height/1_prices.md#8_height/1_prices::lem::dyadic), [`lem::nonalternating`](8_height/1_prices.md#8_height/1_prices::lem::nonalternating), [`def::height_data`](8_height/1_prices.md#8_height/1_prices::def::height_data), [`def::induction`](8_height/1_prices.md#8_height/1_prices::def::induction) |
| 8·2 | [8_height/2_linear](8_height/2_linear.md) | Bound height by group order and prove the strict drops for proper projections. | [`lem::coarse`](8_height/2_linear.md#8_height/2_linear::lem::coarse), [`lem::below`](8_height/2_linear.md#8_height/2_linear::lem::below), [`lem::proper_nonalt`](8_height/2_linear.md#8_height/2_linear::lem::proper_nonalt), [`lem::proper_alt`](8_height/2_linear.md#8_height/2_linear::lem::proper_alt) |
| 8·3 | [8_height/3_closure](8_height/3_closure.md) | Prove section closure and compute characteristic witnesses. | [`lem::sections`](8_height/3_closure.md#8_height/3_closure::lem::sections), [`thm::height`](8_height/3_closure.md#8_height/3_closure::thm::height), [`thm::compute`](8_height/3_closure.md#8_height/3_closure::thm::compute) |
| 9·1 | [9_structure/1_matching](9_structure/1_matching.md) | Retain both sets of row constraints and propagate each proposed root map through a whole component. | [`def::ordinary`](9_structure/1_matching.md#9_structure/1_matching::def::ordinary), [`lem::propagate`](9_structure/1_matching.md#9_structure/1_matching::lem::propagate), [`thm::diagonal`](9_structure/1_matching.md#9_structure/1_matching::thm::diagonal) |
| 9·2 | [9_structure/2_layers](9_structure/2_layers.md) | Match the first nonabelian rows and restore their correlations. | [`def::schedule`](9_structure/2_layers.md#9_structure/2_layers::def::schedule), [`prop::layer`](9_structure/2_layers.md#9_structure/2_layers::prop::layer), [`prop::first`](9_structure/2_layers.md#9_structure/2_layers::prop::first) |
| 9·3 | [9_structure/3_alignment](9_structure/3_alignment.md) | Align the two projections while retaining their original links. | [`lem::alternative`](9_structure/3_alignment.md#9_structure/3_alignment::lem::alternative), [`prop::expand`](9_structure/3_alignment.md#9_structure/3_alignment::prop::expand), [`prop::align`](9_structure/3_alignment.md#9_structure/3_alignment::prop::align) |
| 9·4 | [9_structure/4_common](9_structure/4_common.md) | Recover the intersection from the distinguished actions and count the children of both stages. | [`prop::propagation`](9_structure/4_common.md#9_structure/4_common::prop::propagation), [`lem::pure`](9_structure/4_common.md#9_structure/4_common::lem::pure), [`thm::second`](9_structure/4_common.md#9_structure/4_common::thm::second), [`lem::children`](9_structure/4_common.md#9_structure/4_common::lem::children) |
| 10·1 | [10_abelian/1_equations](10_abelian/1_equations.md) | Pull back one entry, correlate independent copies and solve the nonprincipal equations. | [`lem::entry`](10_abelian/1_equations.md#10_abelian/1_equations::lem::entry), [`lem::copies`](10_abelian/1_equations.md#10_abelian/1_equations::lem::copies), [`prop::equation`](10_abelian/1_equations.md#10_abelian/1_equations::prop::equation), [`prop::nonprincipal`](10_abelian/1_equations.md#10_abelian/1_equations::prop::nonprincipal) |
| 10·2 | [10_abelian/2_homogeneous](10_abelian/2_homogeneous.md) | Count the supporters of a simple type and split the vector task. | [`lem::support`](10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::lem::support), [`lem::cyclic`](10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::lem::cyclic), [`prop::split`](10_abelian/2_homogeneous.md#10_abelian/2_homogeneous::prop::split) |
| 10·3 | [10_abelian/3_preliminary](10_abelian/3_preliminary.md) | Identify the large factor intrinsically and restore direct and split inputs. | [`lem::dominant`](10_abelian/3_preliminary.md#10_abelian/3_preliminary::lem::dominant), [`thm::heavy`](10_abelian/3_preliminary.md#10_abelian/3_preliminary::thm::heavy), [`lem::direct`](10_abelian/3_preliminary.md#10_abelian/3_preliminary::lem::direct), [`lem::aggregate`](10_abelian/3_preliminary.md#10_abelian/3_preliminary::lem::aggregate), [`cor::charges`](10_abelian/3_preliminary.md#10_abelian/3_preliminary::cor::charges) |
| 11·1 | [11_bounds/1_tasks](11_bounds/1_tasks.md) | Give a decreasing rank, sum the fourth powers of task masses and build covers. | [`lem::path`](11_bounds/1_tasks.md#11_bounds/1_tasks::lem::path), [`lem::transitions`](11_bounds/1_tasks.md#11_bounds/1_tasks::lem::transitions), [`lem::count`](11_bounds/1_tasks.md#11_bounds/1_tasks::lem::count), [`lem::covers`](11_bounds/1_tasks.md#11_bounds/1_tasks::lem::covers) |
| 11·2 | [11_bounds/2_reduction](11_bounds/2_reduction.md) | Bound the covers and the number of requests independently of the long local lists. | [`def::pass`](11_bounds/2_reduction.md#11_bounds/2_reduction::def::pass), [`lem::data`](11_bounds/2_reduction.md#11_bounds/2_reduction::lem::data), [`prop::origin`](11_bounds/2_reduction.md#11_bounds/2_reduction::prop::origin), [`prop::pass`](11_bounds/2_reduction.md#11_bounds/2_reduction::prop::pass) |
| 11·3 | [11_bounds/3_small](11_bounds/3_small.md) | Solve elementary and cyclic extensions with the actual wreath top and explicit sources. | [`lem::layers`](11_bounds/3_small.md#11_bounds/3_small::lem::layers), [`lem::irreducible`](11_bounds/3_small.md#11_bounds/3_small::lem::irreducible), [`thm::small`](11_bounds/3_small.md#11_bounds/3_small::thm::small) |
| 11·4 | [11_bounds/4_intersection](11_bounds/4_intersection.md) | Recompress after a reduction and sum the branching costs along a path. | [`lem::trivial`](11_bounds/4_intersection.md#11_bounds/4_intersection::lem::trivial), [`lem::cut`](11_bounds/4_intersection.md#11_bounds/4_intersection::lem::cut), [`lem::candidates`](11_bounds/4_intersection.md#11_bounds/4_intersection::lem::candidates), [`thm::faithful`](11_bounds/4_intersection.md#11_bounds/4_intersection::thm::faithful), [`cor::quotient`](11_bounds/4_intersection.md#11_bounds/4_intersection::cor::quotient) |
| 12·1 | [12_graph/1_main](12_graph/1_main.md) | Recover both groups and derive both witness rates. | [`lem::filters`](12_graph/1_main.md#12_graph/1_main::lem::filters), [`thm::flags`](12_graph/1_main.md#12_graph/1_main::thm::flags), [`lem::service`](12_graph/1_main.md#12_graph/1_main::lem::service), [`thm::transfer`](12_graph/1_main.md#12_graph/1_main::thm::transfer), [`thm::first`](12_graph/1_main.md#12_graph/1_main::thm::first), [`thm::enumeration_witness`](12_graph/1_main.md#12_graph/1_main::thm::enumeration_witness), [`thm::linear`](12_graph/1_main.md#12_graph/1_main::thm::linear), [`thm::main`](12_graph/1_main.md#12_graph/1_main::thm::main) |

## Dependencies

Read the arrows from a prerequisite to the result that uses it. The diagram shows the transitive reduction for whole files. A file may contain more than one algorithm.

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
    m5_8["5·8  Supplement index"]
    m5_7["5·7  Movement"]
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
    m1_1 --> m1_2
    R --> m1_1
    classDef route fill:#e3f3ee,stroke:#246858,color:#163e38
    classDef other fill:#f0f2f5,stroke:#a5acb6,color:#48525f
    class R,m1_1,m1_2,m2_1,m2_2,m2_3,m2_4,m2_5,m3_1,m3_2,m3_3,m3_4,m4_1,m4_2,m4_3,m4_4,m5_1,m5_2,m5_3,m5_4,m6_1,m6_2,m6_3,m6_4,m6_5,m6_6,m6_7,m6_8,m6_9,m6_10,m6_11,m6_12,m6_13,m6_14,m6_15,m6_16,m6_17,m6_18,m6_19,m7_1,m7_2,m7_3,m7_4,m7_5,m7_6,m8_1,m8_2,m8_3,m9_1,m9_2,m9_3,m9_4,m10_1,m10_2,m10_3,m11_1,m11_2,m11_3,m11_4,m12_1 route
    class m3_5,m3_6,m3_7,m3_8,m5_5,m5_6,m5_7,m5_8,m5_9,m5_10,m5_11,m5_12,m5_13,m5_14,m5_15,m5_16,m6_20 other
```
