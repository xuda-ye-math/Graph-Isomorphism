import GITheory.LogSquared.Classical.ActionIndex
import GITheory.LogSquared.Classical.Implement
import GITheory.LogSquared.Classical.Summand
import GITheory.LogSquared.Classical.TensorQuotient
import GITheory.LogSquared.Classical.FourthPower
import GITheory.LogSquared.Classical.Readout
import GITheory.LogSquared.Classical.SearchSpace
import GITheory.LogSquared.Classical.Discharge
import GITheory.LogSquared.Classical.Complement
import GITheory.LogSquared.Classical.FlagFamily
import GITheory.LogSquared.Classical.Schur
import GITheory.LogSquared.Classical.ClassifiedLines
import GITheory.LogSquared.Classical.MatrixFamily
import GITheory.LogSquared.Classical.OddRows
import GITheory.LogSquared.Classical.PairInclusion
import GITheory.LogSquared.Classical.SpOddFlag
import GITheory.LogSquared.Classical.SpEvenFlag
import GITheory.LogSquared.Classical.SuFlag
import GITheory.LogSquared.Classical.MatrixList
import GITheory.LogSquared.Classical.ExactLift
import GITheory.LogSquared.Classical.OrthogonalLift
import GITheory.LogSquared.Classical.PolarInitial
import GITheory.LogSquared.Classical.PolarRecursion
import GITheory.LogSquared.Classical.PolarDualFamily
import GIReduce.LogSquared.Classical.PolarCharge
import GITheory.LogSquared.Classical.PolarReadout
import GITheory.LogSquared.Classical.PolarFourth
import GITheory.LogSquared.Classical.MatrixFourth
import GITheory.LogSquared.Classical.AbsoluteInner
import GIReduce.LogSquared.Classical.Joint
import GIReduce.LogSquared.Classical.MatrixCharge

/-!
# Rational subspace construction and index accounting

The concrete special linear descent constructs its normalizer maps
and chain internally. The extension to a spanning family requires
a section of the concrete central extension. The external Milnor
theorem is checked separately in Integration/LogSquared/Linear.lean.
The minor dialogue counts scalar tests, group products and inverses.
It does not bound the bit cost of these operations.
-/

set_option autoImplicit false

namespace GI.Verification.LogSquaredClassical
open GI.LogSquared.Classical

theorem smallest_entry : 2^3-1 ≤ (2^2-1 : ℕ)^2 :=
  entry (q := 2) (j := 2) le_rfl le_rfl

theorem exact_payment :
    ((3^(2+1)-1)*(3*(3^2-1))) * (2:ℕ)^3 ≤ 3^4*6^3 :=
  paid (q := 3) (j := 2) (p := 3) (h := 6) (by decide) le_rfl (by decide)

#print GI.LogSquared.Classical.Route
#print GI.LogSquared.Classical.Arrow
#print axioms GI.LogSquared.Classical.pencil
#print axioms GI.LogSquared.Classical.direction
#print axioms GI.LogSquared.Classical.hyperplane
#print axioms GI.LogSquared.Classical.exists_cell
#print axioms GI.LogSquared.Classical.dimensions
#print axioms GI.LogSquared.Classical.Arrow.carries
#print axioms GI.LogSquared.Classical.orbit
#print axioms GI.LogSquared.Classical.chart_size
#print axioms GI.LogSquared.Classical.rational_drop
#print axioms GI.LogSquared.Classical.paid
#print axioms GI.LogSquared.Classical.Route.bound
#print axioms GI.LogSquared.Classical.Route.polynomial
#print axioms GI.LogSquared.Classical.index_of_action
#print axioms smallest_entry
#print axioms exact_payment

open Matrix
open scoped MatrixGroups

theorem first_binary (ρ : SL(3,ZMod 2) →* (ZMod 3 ≃ₗ[ZMod 3] ZMod 3)) :
    ∃ x : ZMod 3, x ≠ 0 ∧ Natural.Covered (Natural.images ρ x) 1 := by
  simpa using Natural.short_orbit (p := 2) (by simp) (by decide) ρ

#print GI.LogSquared.Classical.Natural.Family
#print GI.LogSquared.Classical.Natural.Lifts
#check GI.LogSquared.Classical.Natural.short_orbit
#check GI.LogSquared.Classical.Natural.linear_family
#print axioms GI.LogSquared.Classical.Natural.dual_transitive
#print axioms GI.LogSquared.Classical.Natural.Pair.drop
#print axioms GI.LogSquared.Classical.Natural.entrance
#print axioms GI.LogSquared.Classical.Natural.Pair.lift
#print axioms GI.LogSquared.Classical.Natural.inactive
#print axioms GI.LogSquared.Classical.Natural.advance
#print axioms GI.LogSquared.Classical.Natural.build
#print axioms GI.LogSquared.Classical.Natural.short_orbit
#print axioms GI.LogSquared.Classical.Natural.outer_price
#print axioms GI.LogSquared.Classical.Natural.family
#print axioms GI.LogSquared.Classical.Natural.linear_family
#print axioms first_binary

#print GI.LogSquared.Classical.Natural.Splits
#print GI.LogSquared.Classical.Natural.InnerIrreducible
#print axioms GI.LogSquared.Classical.Natural.onto
#print axioms GI.LogSquared.Classical.Natural.central
#print axioms GI.LogSquared.Classical.Natural.extract
#print axioms GI.LogSquared.Classical.Natural.family_of_section
#print axioms GI.LogSquared.Classical.Natural.dual_irreducible

#print axioms GI.LogSquared.Classical.Words.recover
#print axioms GI.LogSquared.Classical.Words.lookup
#print axioms GI.LogSquared.Classical.Words.walk_bound
#print axioms GI.LogSquared.Classical.Natural.reconstruct_spec
#print axioms GI.LogSquared.Classical.Natural.unique
#print axioms GI.LogSquared.Classical.Natural.independent
#print axioms GI.LogSquared.Classical.Natural.recovers
#print axioms GI.LogSquared.Classical.project_mem
#print axioms GI.LogSquared.Classical.project_cell

#print axioms GI.LogSquared.Classical.project_onto
#print axioms GI.LogSquared.Classical.Natural.scan_length
#print axioms GI.LogSquared.Classical.Natural.Respects.scan
#print axioms GI.LogSquared.Classical.Natural.pass_active
#print axioms GI.LogSquared.Classical.Natural.pass_idle
#print axioms GI.LogSquared.Classical.Natural.scan_spec
#print axioms GI.LogSquared.Classical.Natural.vector_spec

#print axioms GI.LogSquared.Classical.Natural.bounded_complete
#print axioms GI.LogSquared.Classical.Natural.listed
#print axioms GI.LogSquared.Classical.Natural.reader_spec
#print axioms GI.LogSquared.Classical.Natural.equalLine_iff
#print axioms GI.LogSquared.Classical.Natural.search_eq
#print axioms GI.LogSquared.Classical.Natural.construct_spec
#print axioms GI.LogSquared.Classical.Natural.rounds_bound
#print axioms GI.LogSquared.Classical.Natural.search_bound

#print axioms GI.LogSquared.Classical.Natural.covectors_spec
#print axioms GI.LogSquared.Classical.Natural.Minors.cross
#print axioms GI.LogSquared.Classical.Natural.Minors.compare_spec
#print axioms GI.LogSquared.Classical.Natural.Minors.thin_spec
#print axioms GI.LogSquared.Classical.Natural.Minors.rounds_spec
#print axioms GI.LogSquared.Classical.Natural.covectors_charged

#print axioms GI.LogSquared.Classical.Natural.Sums.evaluate_spec
#print axioms GI.LogSquared.Classical.Natural.Sums.projectList_spec
#print axioms GI.LogSquared.Classical.Natural.Sums.walk_spec
#print axioms GI.LogSquared.Classical.Natural.Sums.bill_le
#print axioms GI.LogSquared.Classical.Natural.Sums.pick_spec
#print axioms GI.LogSquared.Classical.Natural.Sums.select_spec
#print axioms GI.LogSquared.Classical.Natural.Sums.directions_length
#print axioms GI.LogSquared.Classical.Natural.three_counts

#print axioms GI.LogSquared.Classical.Twist.Data.distinct
#print axioms GI.LogSquared.Classical.Twist.Data.independent
#print axioms GI.LogSquared.Classical.Twist.Data.size
#print axioms GI.LogSquared.Classical.Twist.Data.component_eigen
#print axioms GI.LogSquared.Classical.Twist.Data.rebuild
#print axioms GI.LogSquared.Classical.Twist.Data.weight_line
#print axioms GI.LogSquared.Classical.Twist.Data.full_span
#print axioms GI.LogSquared.Classical.Twist.Data.dimension
#print axioms GI.LogSquared.Classical.Twist.Data.regular_acts
#print axioms GI.LogSquared.Classical.Twist.Data.minimal
#print axioms GI.LogSquared.Classical.Twist.Data.implementing
#print axioms GI.LogSquared.Classical.Twist.Data.intertwines
#print axioms GI.LogSquared.Classical.Twist.Data.recover
#print axioms GI.LogSquared.Classical.Twist.Data.copy
#print axioms GI.LogSquared.Classical.Twist.Data.equivalent
#print axioms GI.LogSquared.Classical.Twist.Data.unique
#print axioms GI.LogSquared.Classical.Twist.Data.projective
#print axioms GI.LogSquared.Classical.Twist.Data.genuine

#print axioms GI.LogSquared.Classical.Twist.Data.detect_maps
#print axioms GI.LogSquared.Classical.Twist.Data.extension
#print axioms GI.LogSquared.Classical.Twist.Data.extend_commutes
#print axioms GI.LogSquared.Classical.Twist.Data.extend_implements
#print axioms GI.LogSquared.Classical.Twist.Data.across
#print axioms GI.LogSquared.Classical.Twist.Data.on_sum
#print axioms GI.LogSquared.Classical.Twist.Data.rigid
#print axioms GI.LogSquared.Classical.Twist.Data.restriction
#print axioms GI.LogSquared.Classical.Twist.Data.evaluation_onto
#print axioms GI.LogSquared.Classical.Twist.Data.recover_tensor
#print axioms GI.LogSquared.Classical.Twist.Data.evaluation_injective
#print axioms GI.LogSquared.Classical.Twist.Data.multiplicity
#print axioms GI.LogSquared.Classical.Twist.Data.copies_map
#print axioms GI.LogSquared.Classical.Twist.Data.evaluation_equivariant
#print axioms GI.LogSquared.Classical.Twist.Data.maximal
#print axioms GI.LogSquared.Classical.Twist.Data.quotient_simple
#print axioms GI.LogSquared.Classical.Twist.Data.project_tensor
#print axioms GI.LogSquared.Classical.Twist.Data.descend

#print axioms GI.LogSquared.Classical.Twist.Data.pair_acts
#print axioms GI.LogSquared.Classical.Twist.Data.pair_symmetry
#print axioms GI.LogSquared.Classical.Twist.Data.graph_vector
#print axioms GI.LogSquared.Classical.Twist.Data.translate_independent
#print axioms GI.LogSquared.Classical.Twist.Data.fixed_line
#print axioms GI.LogSquared.Classical.Twist.Data.stable_vector
#print axioms GI.LogSquared.Classical.Twist.Data.square_basis
#print axioms GI.LogSquared.Classical.Twist.Data.fourth_basis
#print axioms GI.LogSquared.Classical.Twist.Data.rotation_form
#print axioms GI.LogSquared.Classical.Twist.Data.rotation_cancels
#print axioms GI.LogSquared.Classical.Twist.Data.coefficients
#print axioms GI.LogSquared.Classical.Twist.Data.permutation_fourth
#print axioms GI.LogSquared.Classical.Twist.Data.permutation_second

#print axioms GI.LogSquared.Classical.Twist.Data.induce_apply
#print axioms GI.LogSquared.Classical.Twist.Data.induce_equivariant
#print axioms GI.LogSquared.Classical.Twist.Data.induced_embedding
#print axioms GI.LogSquared.Classical.Twist.Data.square_injective
#print axioms GI.LogSquared.Classical.Twist.Data.square_separates
#print axioms GI.LogSquared.Classical.Twist.Data.square_equivariant
#print axioms GI.LogSquared.Classical.Twist.Data.coord_permuted
#print axioms GI.LogSquared.Classical.Twist.Data.readout
#print axioms GI.LogSquared.Classical.Twist.Data.induced_fourth

#print axioms GI.LogSquared.Classical.Natural.several
#print axioms GI.LogSquared.Classical.Twist.Data.fixed_span
#print axioms GI.LogSquared.Classical.Twist.Data.fixed_cover
#print axioms GI.LogSquared.Classical.Twist.Data.fixed_family
#print axioms GI.LogSquared.Classical.Twist.Data.rational_family
#print axioms GI.LogSquared.Classical.Twist.Data.product_phase
#print axioms GI.LogSquared.Classical.Twist.Data.product_acts
#print axioms GI.LogSquared.Classical.Twist.Data.product_symmetry
#print axioms GI.LogSquared.Classical.Twist.Data.Factors.join
#print axioms GI.LogSquared.Classical.Twist.Data.Factors.permuted
#print axioms GI.LogSquared.Classical.Twist.Data.Factors.coordinates
#print axioms GI.LogSquared.Classical.Twist.Data.Factors.rational_span
#print axioms GI.LogSquared.Classical.Twist.Data.Factors.rational
#print axioms GI.LogSquared.Classical.Twist.Data.BasisExtension.square
#print axioms GI.LogSquared.Classical.Twist.Data.BasisExtension.injective
#print axioms GI.LogSquared.Classical.Twist.Data.square_natural
#print axioms GI.LogSquared.Classical.Twist.Data.extend_vector
#print axioms GI.LogSquared.Classical.Twist.Data.extend_fourth
#print axioms GI.LogSquared.Classical.Twist.Data.fourth_rank
#print axioms GI.LogSquared.Classical.Twist.Data.Factors.ground
#print axioms GI.LogSquared.Classical.Twist.Data.Factors.ground_span
#print axioms GI.LogSquared.Classical.Twist.Data.aligned_square
#print axioms GI.LogSquared.Classical.Twist.Data.aligned_contra
#print axioms GI.LogSquared.Classical.Twist.Data.fourth_lifts
#print axioms GI.LogSquared.Classical.Twist.Data.Marked.prod
#print axioms GI.LogSquared.Classical.Twist.Data.Marked.pad
#print axioms GI.LogSquared.Classical.Twist.Data.Marked.combined
#print axioms GI.LogSquared.Classical.Twist.Data.Marked.transfer
#print axioms GI.LogSquared.Classical.Twist.Data.search_volume
#print axioms GI.LogSquared.Classical.Twist.Data.descent_volume
#print axioms GI.LogSquared.Classical.Twist.Data.search_long
#print axioms GI.LogSquared.Classical.Twist.Data.Marked.search
#print axioms GI.LogSquared.Classical.Twist.Data.Factors.search_spans
#print axioms GI.LogSquared.Classical.Twist.Data.search_family

#print axioms GI.LogSquared.Classical.Twist.Data.pure_ne_zero
#print axioms GI.LogSquared.Classical.Twist.Data.step_nonzero
#print axioms GI.LogSquared.Classical.Twist.Data.step_equivariant
#print axioms GI.LogSquared.Classical.Twist.Data.trivialFactor
#print axioms GI.LogSquared.Classical.Twist.Data.Track.stop
#print axioms GI.LogSquared.Classical.Twist.Data.step_size
#print axioms GI.LogSquared.Classical.Twist.Data.Track.step
#print axioms GI.LogSquared.Classical.Twist.Data.marked_tuples
#print axioms GI.LogSquared.Classical.Twist.Data.Track.spans
#print axioms GI.LogSquared.Classical.Twist.Data.Track.family
#print axioms GI.LogSquared.Classical.Twist.Data.central_commute
#print axioms GI.LogSquared.Classical.Twist.Data.difference_moved
#print axioms GI.LogSquared.Classical.Twist.Data.simple_abelian
#print axioms GI.LogSquared.Classical.Twist.Data.scalar_character
#print axioms GI.LogSquared.Classical.Twist.Data.actionOn
#print axioms GI.LogSquared.Classical.Twist.Data.common_scalar
#print axioms GI.LogSquared.Classical.Twist.Data.choose_central
#print axioms GI.LogSquared.Classical.Twist.Data.weight_stable
#print axioms GI.LogSquared.Classical.Twist.Data.sum_apply
#print axioms GI.LogSquared.Classical.Twist.Data.sum_mem
#print axioms GI.LogSquared.Classical.Twist.Data.central_onto
#print axioms GI.LogSquared.Classical.Twist.Data.central_commutes
#print axioms GI.LogSquared.Classical.Twist.Data.moved_of_simple
#print axioms GI.LogSquared.Classical.Twist.Data.Parameters.data
#print axioms GI.LogSquared.Classical.Twist.Data.Parameters.centralizes
#print axioms GI.LogSquared.Classical.Twist.Data.Parameters.operators_act
#print axioms GI.LogSquared.Classical.Twist.Data.Parameters.complement_implements
#print axioms GI.LogSquared.Classical.Twist.Data.Parameters.project_equivariant
#print axioms GI.LogSquared.Classical.Twist.Data.Parameters.active
#print axioms GI.LogSquared.Classical.Twist.Data.Parameters.quotient

#print axioms GI.LogSquared.Classical.Twist.Data.realize
#print axioms GI.LogSquared.Classical.Twist.Data.realize_full
#print axioms GI.LogSquared.Classical.Twist.Data.inject_parameter
#print axioms GI.LogSquared.Classical.Twist.Data.restriction_preserves
#print axioms GI.LogSquared.Classical.Twist.Data.AllTracks.small
#print axioms GI.LogSquared.Classical.Twist.Data.AllTracks.next
#print axioms GI.LogSquared.Classical.Twist.Data.AmbientForm.character
#print axioms GI.LogSquared.Classical.Twist.Data.AmbientForm.full
#print axioms GI.LogSquared.Classical.Twist.Data.CentralSections.projective
#print axioms GI.LogSquared.Classical.Twist.Data.CentralSections.sections
#print axioms GI.LogSquared.Classical.Twist.Data.power_unit
#print axioms GI.LogSquared.Classical.Twist.Data.Ladder.tracks
#print axioms GI.LogSquared.Classical.Twist.Data.base_scalar
#print axioms GI.LogSquared.Classical.Twist.Data.Absolute.simple
#print axioms GI.LogSquared.Classical.Twist.Data.simple_moved
#print axioms GI.LogSquared.Classical.Twist.Data.Ladder.search
#print axioms GI.LogSquared.Classical.Twist.Data.Ladder.output

#print axioms GI.LogSquared.Classical.Twist.Data.finite_derived
#print axioms GI.LogSquared.Classical.Twist.Data.FiniteSections.upgrade
#print axioms GI.LogSquared.Classical.Twist.Data.toInner_map
#print axioms GI.LogSquared.Classical.Twist.Data.toInner_index
#print axioms GI.LogSquared.Classical.Twist.Data.natural_volume
#print axioms GI.LogSquared.Classical.Twist.Data.index_budget
#print axioms GI.LogSquared.Classical.Twist.Data.Ladder.search_bound
#print axioms GI.LogSquared.Classical.Twist.Data.Ladder.bounded
#print axioms GI.LogSquared.Classical.Twist.Data.Ladder.of_cfsg

#print axioms GI.LogSquared.Classical.Twist.Data.natural_faithful
#print axioms GI.LogSquared.Classical.Twist.Data.matrix_family

#print axioms GI.LogSquared.Classical.Twist.Data.Alternating.skew
#print axioms GI.LogSquared.Classical.Twist.Data.Alternating.odd_hit
#print axioms GI.LogSquared.Classical.Twist.Data.Alternating.symmetric
#print axioms GI.LogSquared.Classical.Twist.Data.Alternating.even_hit
#print axioms GI.LogSquared.Classical.Twist.Data.Alternating.shear_mul
#print axioms GI.LogSquared.Classical.Twist.Data.Alternating.shear_add
#print axioms GI.LogSquared.Classical.Twist.Data.Alternating.shear_smul
#print axioms GI.LogSquared.Classical.Twist.Data.Alternating.shear_isometry
#print axioms GI.LogSquared.Classical.Twist.Data.Alternating.shear_equiv
#print axioms GI.LogSquared.Classical.Twist.Data.Alternating.PlaneAction.mul
#print axioms GI.LogSquared.Classical.Twist.Data.Alternating.PlaneAction.block_mul
#print axioms GI.LogSquared.Classical.Twist.Data.Alternating.PlaneAction.central
#print axioms GI.LogSquared.Classical.Twist.Data.Alternating.PlaneAction.parameters
#print axioms GI.LogSquared.Classical.Twist.Data.Alternating.PlaneAction.nonscalar
#print axioms GI.LogSquared.Classical.Twist.Data.Inclusion.refl
#print axioms GI.LogSquared.Classical.Twist.Data.Inclusion.comp
#print axioms GI.LogSquared.Classical.Twist.Data.Inclusion.ambient
#print axioms GI.LogSquared.Classical.Twist.Data.Inclusion.even
#print axioms GI.LogSquared.Classical.Twist.Data.Alternating.even_invariant
#print axioms GI.LogSquared.Classical.Twist.Data.marked_pair

#print axioms GI.LogSquared.Classical.Twist.Data.scalar_kernel
#print axioms GI.LogSquared.Classical.Twist.Data.nonscalar_image
#print axioms GI.LogSquared.Classical.Twist.Data.Symplectic.form
#print axioms GI.LogSquared.Classical.Twist.Data.Symplectic.bracket_matrix
#print axioms GI.LogSquared.Classical.Twist.Data.Symplectic.mem_iff
#print axioms GI.LogSquared.Classical.Twist.Data.Symplectic.invariant
#print axioms GI.LogSquared.Classical.Twist.Data.Symplectic.act_realize
#print axioms GI.LogSquared.Classical.Twist.Data.Symplectic.coords_form
#print axioms GI.LogSquared.Classical.Twist.Data.Symplectic.motion_injective
#print axioms GI.LogSquared.Classical.Twist.Data.Symplectic.planeAct_fromPlane
#print axioms GI.LogSquared.Classical.Twist.Data.Symplectic.planeAct_embed
#print axioms GI.LogSquared.Classical.Twist.Data.Symplectic.inclusion
#print axioms GI.LogSquared.Classical.Twist.Data.Symplectic.preserved
#print axioms GI.LogSquared.Classical.Twist.Data.Symplectic.acts_block
#print axioms GI.LogSquared.Classical.Twist.Data.Symplectic.stabilizer
#print axioms GI.LogSquared.Classical.Twist.Data.Symplectic.block_iff
#print axioms GI.LogSquared.Classical.Twist.Data.Symplectic.rows
#print axioms GI.LogSquared.Classical.Twist.Data.Symplectic.test_image
#print axioms GI.LogSquared.Classical.Twist.Data.Symplectic.pull
#print axioms GI.LogSquared.Classical.Twist.Data.Symplectic.small_flag
#print axioms GI.LogSquared.Classical.Twist.Data.Symplectic.marks
#print axioms GI.LogSquared.Classical.Twist.Data.Symplectic.odd_step
#print axioms GI.LogSquared.Classical.Twist.Data.Symplectic.odd_flag
#print axioms GI.LogSquared.Classical.Twist.Data.Symplectic.odd_ladder

#print axioms GI.LogSquared.Classical.Twist.Data.Symplectic.head_pair
#print axioms GI.LogSquared.Classical.Twist.Data.Symplectic.head_act
#print axioms GI.LogSquared.Classical.Twist.Data.Symplectic.pairRow_mul
#print axioms GI.LogSquared.Classical.Twist.Data.Symplectic.pairRow_block
#print axioms GI.LogSquared.Classical.Twist.Data.Symplectic.pairRow_zero
#print axioms GI.LogSquared.Classical.Twist.Data.Symplectic.pairParameters
#print axioms GI.LogSquared.Classical.Twist.Data.Symplectic.second_move
#print axioms GI.LogSquared.Classical.Twist.Data.Symplectic.pair_test_image
#print axioms GI.LogSquared.Classical.Twist.Data.Symplectic.pair_marks
#print axioms GI.LogSquared.Classical.Twist.Data.Symplectic.even_step
#print axioms GI.LogSquared.Classical.Twist.Data.Symplectic.even_flag
#print axioms GI.LogSquared.Classical.Twist.Data.Symplectic.even_ladder

#print axioms GI.LogSquared.Classical.Twist.Data.Unitary.correction
#print axioms GI.LogSquared.Classical.Twist.Data.Unitary.detect
#print axioms GI.LogSquared.Classical.Twist.Data.Unitary.trace_card
#print axioms GI.LogSquared.Classical.Twist.Data.Unitary.mem_iff
#print axioms GI.LogSquared.Classical.Twist.Data.Unitary.invariant
#print axioms GI.LogSquared.Classical.Twist.Data.Unitary.det_act
#print axioms GI.LogSquared.Classical.Twist.Data.Unitary.act_realize
#print axioms GI.LogSquared.Classical.Twist.Data.Unitary.has_chart
#print axioms GI.LogSquared.Classical.Twist.Data.Unitary.lift_apply
#print axioms GI.LogSquared.Classical.Twist.Data.Unitary.onto
#print axioms GI.LogSquared.Classical.Twist.Data.Unitary.block_det
#print axioms GI.LogSquared.Classical.Twist.Data.Unitary.fixes_block
#print axioms GI.LogSquared.Classical.Twist.Data.Unitary.stabilizer
#print axioms GI.LogSquared.Classical.Twist.Data.Unitary.block_iff
#print axioms GI.LogSquared.Classical.Twist.Data.Unitary.row_mul
#print axioms GI.LogSquared.Classical.Twist.Data.Unitary.row_commute
#print axioms GI.LogSquared.Classical.Twist.Data.Unitary.block_central
#print axioms GI.LogSquared.Classical.Twist.Data.Unitary.block_row
#print axioms GI.LogSquared.Classical.Twist.Data.Unitary.parameters
#print axioms GI.LogSquared.Classical.Twist.Data.Unitary.test_image
#print axioms GI.LogSquared.Classical.Twist.Data.Unitary.inclusion
#print axioms GI.LogSquared.Classical.Twist.Data.Unitary.pull
#print axioms GI.LogSquared.Classical.Twist.Data.Unitary.small_flag
#print axioms GI.LogSquared.Classical.Twist.Data.Unitary.marks
#print axioms GI.LogSquared.Classical.Twist.Data.Unitary.pair_inv
#print axioms GI.LogSquared.Classical.Twist.Data.Unitary.col_card
#print axioms GI.LogSquared.Classical.Twist.Data.Unitary.step
#print axioms GI.LogSquared.Classical.Twist.Data.Unitary.flag
#print axioms GI.LogSquared.Classical.Twist.Data.Unitary.ladder

#print axioms GI.LogSquared.Classical.Twist.Data.removeAt_hull
#print axioms GI.LogSquared.Classical.Twist.Data.pivot_hit
#print axioms GI.LogSquared.Classical.Twist.Data.pivot_none
#print axioms GI.LogSquared.Classical.Twist.Data.cut_hull
#print axioms GI.LogSquared.Classical.Twist.Data.cut_length
#print axioms GI.LogSquared.Classical.Twist.Data.select_mem
#print axioms GI.LogSquared.Classical.Twist.Data.select_zero
#print axioms GI.LogSquared.Classical.Twist.Data.select_length
#print axioms GI.LogSquared.Classical.Twist.Data.select_spans
#print axioms GI.LogSquared.Classical.Twist.Data.solve_length
#print axioms GI.LogSquared.Classical.Twist.Data.solve_mem
#print axioms GI.LogSquared.Classical.Twist.Data.tests_length
#print axioms GI.LogSquared.Classical.Twist.Data.tests_iff
#print axioms GI.LogSquared.Classical.Twist.Data.fixed_solve
#print axioms GI.LogSquared.Classical.Twist.Data.samples_length
#print axioms GI.LogSquared.Classical.Twist.Data.sample_mem
#print axioms GI.LogSquared.Classical.Twist.Data.samples_span
#print axioms GI.LogSquared.Classical.Twist.Data.seeds_spec
#print axioms GI.LogSquared.Classical.Twist.Data.unique_project
#print axioms GI.LogSquared.Classical.Twist.Data.joined_length
#print axioms GI.LogSquared.Classical.Twist.Data.joined_ne
#print axioms GI.LogSquared.Classical.Twist.Data.output_iff
#print axioms GI.LogSquared.Classical.Twist.Data.output_spec
#print axioms GI.LogSquared.Classical.Twist.Data.tuples_all
#print axioms GI.LogSquared.Classical.Twist.Data.tuples_size
#print axioms GI.LogSquared.Classical.Twist.Data.tuples_bound
#print axioms GI.LogSquared.Classical.Twist.Data.fixedList_spec
#print axioms GI.LogSquared.Classical.Twist.Data.fourth_list
#print axioms GI.LogSquared.Classical.Twist.Data.matrix_list

#print axioms GI.LogSquared.Classical.Twist.Data.Elimination.find_spec
#print axioms GI.LogSquared.Classical.Twist.Data.Elimination.rows_spec
#print axioms GI.LogSquared.Classical.Twist.Data.Elimination.reduce_spec
#print axioms GI.LogSquared.Classical.Twist.Data.Elimination.run_spec
#print axioms GI.LogSquared.Classical.Twist.Data.Elimination.choose_spec
#print axioms GI.LogSquared.Classical.Twist.Data.Elimination.allFixed_spec
#print axioms GI.LogSquared.Classical.Twist.Data.Elimination.final_spec
#print axioms GI.LogSquared.Classical.Twist.Data.Distinct.compare_spec
#print axioms GI.LogSquared.Classical.Twist.Data.Distinct.repeats_spec
#print axioms GI.LogSquared.Classical.Twist.Data.Distinct.prune_spec
#print axioms GI.LogSquared.Classical.Twist.Data.search_counts
#print axioms GI.LogSquared.Classical.Twist.Data.matrix_counts

#print axioms GI.LogSquared.Classical.Polar.Extension.independent
#print axioms GI.LogSquared.Classical.Polar.Extension.transport
#print axioms GI.LogSquared.Classical.Polar.Extension.right
#print axioms GI.LogSquared.Classical.Polar.Extension.left
#print axioms GI.LogSquared.Classical.Polar.Extension.shear
#print axioms GI.LogSquared.Classical.Polar.Heads.silent
#print axioms GI.LogSquared.Classical.Polar.Heads.quiet_lift
#print axioms GI.LogSquared.Classical.Polar.Heads.project_C
#print axioms GI.LogSquared.Classical.Polar.Heads.add_first
#print axioms GI.LogSquared.Classical.Polar.Heads.add_second
#print axioms GI.LogSquared.Classical.Polar.Heads.invariant
#print axioms GI.LogSquared.Classical.Polar.Chart.rest_mem
#print axioms GI.LogSquared.Classical.Polar.Chart.span
#print axioms GI.LogSquared.Classical.Polar.Heads.central_add
#print axioms GI.LogSquared.Classical.Polar.Heads.central_over
#print axioms GI.LogSquared.Classical.Polar.Heads.axis_zero
#print axioms GI.LogSquared.Classical.Polar.Heads.rest_zero
#print axioms GI.LogSquared.Classical.Polar.Heads.factor
#print axioms GI.LogSquared.Classical.Polar.Heads.defect_over
#print axioms GI.LogSquared.Classical.Polar.Heads.cross_defect
#print axioms GI.LogSquared.Classical.Polar.Heads.over
#print axioms GI.LogSquared.Classical.Polar.Heads.equivariant
#print axioms GI.LogSquared.Classical.Polar.Heads.defect_add
#print axioms GI.LogSquared.Classical.Polar.Heads.corrected_add
#print axioms GI.LogSquared.Classical.Polar.tail_regular
#print axioms GI.LogSquared.Classical.Polar.slide_apply
#print axioms GI.LogSquared.Classical.Polar.slide_partner
#print axioms GI.LogSquared.Classical.Polar.chart
#print axioms GI.LogSquared.Classical.Polar.Heads.exact_lift

#print axioms GI.LogSquared.Classical.Polar.isRow_slide
#print axioms GI.LogSquared.Classical.Polar.IsRow.unique
#print axioms GI.LogSquared.Classical.Polar.IsRow.conj
#print axioms GI.LogSquared.Classical.Polar.IsRow.stable
#print axioms GI.LogSquared.Classical.Polar.IsRow.sum
#print axioms GI.LogSquared.Classical.Polar.IsRow.turn
#print axioms GI.LogSquared.Classical.Polar.IsRow.cross
#print axioms GI.LogSquared.Classical.Polar.IsRow.diagonal
#print axioms GI.LogSquared.Classical.Polar.IsRow.move
#print axioms GI.LogSquared.Classical.Polar.Frame.shear
#print axioms GI.LogSquared.Classical.Polar.Frame.quietX
#print axioms GI.LogSquared.Classical.Polar.Frame.quietY
#print axioms GI.LogSquared.Classical.Polar.Frame.quietZ
#print axioms GI.LogSquared.Classical.Polar.Frame.quietH
#print axioms GI.LogSquared.Classical.Polar.Frame.heads
#print axioms GI.LogSquared.Classical.Polar.extend_apply
#print axioms GI.LogSquared.Classical.Polar.extend_rest
#print axioms GI.LogSquared.Classical.Polar.triple
#print axioms GI.LogSquared.Classical.Polar.three_planes
#print axioms GI.LogSquared.Classical.Polar.Frame.inj
#print axioms GI.LogSquared.Classical.Polar.Frame.faithful
#print axioms GI.LogSquared.Classical.Polar.orthogonal_lift

#print axioms GI.LogSquared.Classical.Polar.Frame.center_test
#print axioms GI.LogSquared.Classical.Polar.Frame.noncentral
#print axioms GI.LogSquared.Classical.Polar.Frame.quotient_ne
#print axioms GI.LogSquared.Classical.Polar.scalars_normal
#print axioms GI.LogSquared.Classical.Polar.scalar_trivial
#print axioms GI.LogSquared.Classical.Polar.initial_motion
#print axioms GI.LogSquared.Classical.Polar.detect
#print axioms GI.LogSquared.Classical.Polar.one_pair
#print axioms GI.LogSquared.Classical.Polar.spread
#print axioms GI.LogSquared.Classical.Polar.arrow
#print axioms GI.LogSquared.Classical.Polar.polar_bound
#print axioms GI.LogSquared.Classical.Polar.polar_drop
#print axioms GI.LogSquared.Classical.Polar.frame_bound
#print axioms GI.LogSquared.Classical.Polar.initial_bound

#print axioms GI.LogSquared.Classical.Polar.clear_tail
#print axioms GI.LogSquared.Classical.Polar.normal_form
#print axioms GI.LogSquared.Classical.Polar.preserves_cell
#print axioms GI.LogSquared.Classical.Polar.normalized_drop
#print axioms GI.LogSquared.Classical.Polar.full_size
#print axioms GI.LogSquared.Classical.Polar.derived_size
#print axioms GI.LogSquared.Classical.Polar.extend_injective
#print axioms GI.LogSquared.Classical.Polar.card_step
#print axioms GI.LogSquared.Classical.Polar.counted_triple
#print axioms GI.LogSquared.Classical.Polar.deeper_index
#print axioms GI.LogSquared.Classical.Polar.moving
#print axioms GI.LogSquared.Classical.Polar.coset_cover
#print axioms GI.LogSquared.Classical.Polar.back
#print axioms GI.LogSquared.Classical.Polar.paid
#print axioms GI.LogSquared.Classical.Polar.small_order
#print axioms GI.LogSquared.Classical.Polar.as_partner
#print axioms GI.LogSquared.Classical.Polar.opposite
#print axioms GI.LogSquared.Classical.Polar.intermediate
#print axioms GI.LogSquared.Classical.Polar.reach
#print axioms GI.LogSquared.Classical.Polar.head_transitive
#print axioms GI.LogSquared.Classical.Polar.pairs
#print axioms GI.LogSquared.Classical.Polar.slide_add
#print axioms GI.LogSquared.Classical.Polar.closure
#print axioms GI.LogSquared.Classical.Polar.all_rows
#print axioms GI.LogSquared.Classical.Polar.extend_row
#print axioms GI.LogSquared.Classical.Polar.tail_erases
#print axioms GI.LogSquared.Classical.Polar.axes
#print axioms GI.LogSquared.Classical.Polar.peel
#print axioms GI.LogSquared.Classical.Polar.erased_full
#print axioms GI.LogSquared.Classical.Polar.erased
#print axioms GI.LogSquared.Classical.Polar.erases_of_quiet
#print axioms GI.LogSquared.Classical.Polar.fixed_line
#print axioms GI.LogSquared.Classical.Polar.small_stop
#print axioms GI.LogSquared.Classical.Polar.inactive
#print axioms GI.LogSquared.Classical.Polar.descend
#print axioms GI.LogSquared.Classical.Polar.short

#print axioms GI.LogSquared.Classical.Polar.orbit_family
#print axioms GI.LogSquared.Classical.Polar.absorb
#print axioms GI.LogSquared.Classical.Polar.outer_index
#print axioms GI.LogSquared.Classical.Polar.family_bound
#print axioms GI.LogSquared.Classical.Polar.dual_family

#print axioms GI.LogSquared.Classical.Polar.probe_apply
#print axioms GI.LogSquared.Classical.Polar.probe_axis
#print axioms GI.LogSquared.Classical.Polar.probe_fixed
#print axioms GI.LogSquared.Classical.Polar.multiple
#print axioms GI.LogSquared.Classical.Polar.probe_form
#print axioms GI.LogSquared.Classical.Polar.probe_detects
#print axioms GI.LogSquared.Classical.Polar.hit_iff
#print axioms GI.LogSquared.Classical.Polar.scan_length
#print axioms GI.LogSquared.Classical.Polar.scan_natural
#print axioms GI.LogSquared.Classical.Polar.word_eq
#print axioms GI.LogSquared.Classical.Polar.operators_over
#print axioms GI.LogSquared.Classical.Polar.operators_conj
#print axioms GI.LogSquared.Classical.Polar.comm_map
#print axioms GI.LogSquared.Classical.Polar.act_map
#print axioms GI.LogSquared.Classical.Polar.project_map
#print axioms GI.LogSquared.Classical.Polar.tests_map
#print axioms GI.LogSquared.Classical.Polar.tests_none
#print axioms GI.LogSquared.Classical.Polar.tests_some
#print axioms GI.LogSquared.Classical.Polar.schedule_of_frame
#print axioms GI.LogSquared.Classical.Polar.schedule
#print axioms GI.LogSquared.Classical.Polar.rows_next
#print axioms GI.LogSquared.Classical.Polar.Schedule.shape
#print axioms GI.LogSquared.Classical.Polar.Schedule.related
#print axioms GI.LogSquared.Classical.Polar.Schedule.subspace
#print axioms GI.LogSquared.Classical.Polar.last_list
#print axioms GI.LogSquared.Classical.Polar.inactive_list
#print axioms GI.LogSquared.Classical.Polar.result_up
#print axioms GI.LogSquared.Classical.Polar.run_step
#print axioms GI.LogSquared.Classical.Polar.Schedule.run
#print axioms GI.LogSquared.Classical.Polar.singleton_full
#print axioms GI.LogSquared.Classical.Polar.build_spec
#print axioms GI.LogSquared.Classical.Polar.dual_list
#print axioms GI.LogSquared.Classical.Polar.pair_count
#print axioms GI.LogSquared.Classical.Polar.projector_count

#print axioms GI.LogSquared.Classical.Twist.Data.pure_nonzero
#print axioms GI.LogSquared.Classical.Twist.Data.left_factor
#print axioms GI.LogSquared.Classical.Twist.Data.right_factor
#print axioms GI.LogSquared.Classical.Twist.Data.pure_line
#print axioms GI.LogSquared.Classical.Twist.Data.products_length
#print axioms GI.LogSquared.Classical.Twist.Data.products_mem
#print axioms GI.LogSquared.Classical.Twist.Data.products_span
#print axioms GI.LogSquared.Classical.Twist.Data.FullList.injective
#print axioms GI.LogSquared.Classical.Twist.Data.FullList.products_distinct
#print axioms GI.LogSquared.Classical.Twist.Data.FullList.acted
#print axioms GI.LogSquared.Classical.Twist.Data.FullList.square
#print axioms GI.LogSquared.Classical.Twist.Data.FullList.fourth
#print axioms GI.LogSquared.Classical.Twist.Data.listed_full
#print axioms GI.LogSquared.Classical.Twist.Data.project_image
#print axioms GI.LogSquared.Classical.Twist.Data.FullList.transport
#print axioms GI.LogSquared.Classical.Twist.Data.dual_pair_acts
#print axioms GI.LogSquared.Classical.Twist.Data.pairing_apply
#print axioms GI.LogSquared.Classical.Twist.Data.square_intertwine
#print axioms GI.LogSquared.Classical.Twist.Data.pairing_acts
#print axioms GI.LogSquared.Classical.Twist.Data.dualProducts_length
#print axioms GI.LogSquared.Classical.Twist.Data.unpair_acts
#print axioms GI.LogSquared.Classical.Twist.Data.from_fixed
#print axioms GI.LogSquared.Classical.Twist.Data.from_dual
#print axioms GI.LogSquared.Classical.Twist.Data.FourthLines.paired
#print axioms GI.LogSquared.Classical.Twist.Data.Lists.fourth
#print axioms GI.LogSquared.Classical.Polar.polar_fourth

#print axioms GI.LogSquared.Classical.Twist.Data.Absolute.inner
#print axioms GI.LogSquared.Classical.Twist.Data.Absolute.pull

end GI.Verification.LogSquaredClassical
