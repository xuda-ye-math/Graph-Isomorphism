import GIReduce.LogSquared.Coordinates.NativeRealized
import GIReduce.LogSquared.Coordinates.NativeEnd
import GIReduce.LogSquared.Coordinates.NativeTableInput
import GIReduce.LogSquared.Coordinates.WholeIndex
import GIReduce.LogSquared.Coordinates.NativeKernel
import GIReduce.LogSquared.Coordinates.NativeSource
import GIReduce.LogSquared.Coordinates.NativeFamily
import GIReduce.LogSquared.Coordinates.Leaf

/-!
# Refined fourth-power labels and conditional table matching

The projective extension is constructed. Mixed scalar replies and a matching answer remain inputs.
The corrected entry bound covers mixed reply counts and scalar recovery, not the full RAM execution.
-/

set_option autoImplicit false

#print GI.LogSquared.Coordinates.Aligned
#print GI.LogSquared.Coordinates.SlotData
#print GI.LogSquared.Coordinates.MatchTable.Local
#check GI.LogSquared.Coordinates.MatchTable.leaf
#print axioms GI.Vector.Coordinates.Family.transfer_mul
#print axioms GI.Vector.Coordinates.Decomposition.Scheme.joint
#print axioms GI.Vector.Coordinates.Decomposition.Scheme.onto

#print axioms GI.LogSquared.Coordinates.Aligned.follows
#print axioms GI.LogSquared.Coordinates.Aligned.width

#print axioms GI.LogSquared.Coordinates.SlotData.product
#print axioms GI.LogSquared.Coordinates.SlotData.positive
#print axioms GI.LogSquared.Coordinates.SlotData.estimate


#print axioms GI.LogSquared.Coordinates.Combine.inhabited
#print axioms GI.LogSquared.Coordinates.Combine.carry

#print axioms GI.LogSquared.Coordinates.LineTable.double_copy
#print axioms GI.LogSquared.Coordinates.LineTable.copy_size
#print axioms GI.LogSquared.Coordinates.LineTable.copy_compatible

#print axioms GI.LogSquared.Coordinates.Refinement.count
#print axioms GI.LogSquared.Coordinates.Refinement.bounds

#print axioms GI.LogSquared.Coordinates.Refinement.zero
#print axioms GI.LogSquared.Coordinates.Refinement.send_one
#print axioms GI.LogSquared.Coordinates.Refinement.send_mul

#print axioms GI.LogSquared.Coordinates.MatchTable.matrix_exact
#print axioms GI.LogSquared.Coordinates.MatchTable.short
#print axioms GI.LogSquared.Coordinates.MatchTable.solutions
#print axioms GI.LogSquared.Coordinates.MatchTable.correct
#print axioms GI.LogSquared.Coordinates.MatchTable.work

#print axioms GI.LogSquared.Coordinates.Moving.joined_bounds

#print axioms GI.LogSquared.Coordinates.MatchTable.positive
#print axioms GI.LogSquared.Coordinates.MatchTable.rows
#print axioms GI.LogSquared.Coordinates.MatchTable.leaf

#print axioms GI.LogSquared.Coordinates.LineTable.ne
#print axioms GI.LogSquared.Coordinates.LineTable.joint
#print axioms GI.LogSquared.Coordinates.LineTable.right_inverse
#print axioms GI.LogSquared.Coordinates.LineTable.unique
#print axioms GI.LogSquared.Coordinates.LineTable.kernels

#print axioms GI.LogSquared.Coordinates.stable
#print axioms GI.LogSquared.Coordinates.select_zero
#print axioms GI.LogSquared.Coordinates.unique_choice

#print axioms GI.LogSquared.Coordinates.LineTable.located
#print axioms GI.LogSquared.Coordinates.LineTable.move_eq
#print axioms GI.LogSquared.Coordinates.LineTable.move_sends
#print axioms GI.LogSquared.Coordinates.LineTable.locate_iff

#print axioms GI.LogSquared.Coordinates.MatchTable.compatible
#print axioms GI.LogSquared.Coordinates.MatchTable.match_iff
#print axioms GI.LogSquared.Coordinates.MatchTable.entry_iff

#print axioms GI.LogSquared.Coordinates.LineTable.Sends.equation
#print axioms GI.LogSquared.Coordinates.LineTable.Sends.value
#print axioms GI.LogSquared.Coordinates.LineTable.test_iff
#print axioms GI.LogSquared.Coordinates.LineTable.Sends.factor_ne
#print axioms GI.LogSquared.Coordinates.LineTable.Sends.iff_zero
#print axioms GI.LogSquared.Coordinates.LineTable.Sends.unique
#print axioms GI.LogSquared.Coordinates.LineTable.Sends.transition

#print axioms GI.LogSquared.Coordinates.MatchTable.hits
#print axioms GI.LogSquared.Coordinates.MatchTable.empty
#print axioms GI.LogSquared.Coordinates.MatchTable.fixed_iff
#print axioms GI.LogSquared.Coordinates.MatchTable.moved
#print axioms GI.LogSquared.Coordinates.MatchTable.fixed_image

#print axioms GI.LogSquared.Coordinates.Moving.uncompressed
#print axioms GI.LogSquared.Coordinates.Moving.original_singleton
#print axioms GI.LogSquared.Coordinates.Moving.original_whole
#print axioms GI.LogSquared.Coordinates.Moving.no_repetition

#print axioms GI.LogSquared.Coordinates.LineTable.along_length
#print axioms GI.LogSquared.Coordinates.LineTable.along_read
#print axioms GI.LogSquared.Coordinates.LineTable.along_cover
#print axioms GI.LogSquared.Coordinates.LineTable.rebase

#print axioms GI.LogSquared.Coordinates.LineTable.compatible
#print axioms GI.LogSquared.Coordinates.LineTable.refined_size
#print axioms GI.LogSquared.Coordinates.LineTable.refined_move

#print axioms GI.LogSquared.Coordinates.Representatives.table_eq
#print axioms GI.LogSquared.Coordinates.Representatives.selected

#print axioms GI.LogSquared.Coordinates.Refinement.prior_onto
#print axioms GI.LogSquared.Coordinates.Refinement.prior_equivariant
#print axioms GI.LogSquared.Coordinates.Refinement.prior_stabilizer
#print axioms GI.LogSquared.Coordinates.Refinement.prior_match
#print axioms GI.LogSquared.Coordinates.Refinement.full_output

#print axioms GI.LogSquared.Coordinates.MatchTable.table_compatible
#print axioms GI.LogSquared.Coordinates.MatchTable.power_match
#print axioms GI.LogSquared.Coordinates.MatchTable.includes
#print axioms GI.LogSquared.Coordinates.MatchTable.projective
#print axioms GI.LogSquared.Coordinates.MatchTable.recover

#print axioms GI.LogSquared.Coordinates.Refinement.slot_nontrivial

#print axioms GI.LogSquared.Coordinates.detects
#print axioms GI.LogSquared.Coordinates.pivot_value
#print axioms GI.LogSquared.Coordinates.section_eq
#print axioms GI.LogSquared.Coordinates.compare
#print axioms GI.LogSquared.Coordinates.same_line

#print axioms GI.LogSquared.Coordinates.Representatives.transitions

#print axioms GI.LogSquared.Coordinates.absolute_of_span
#print axioms GI.LogSquared.Coordinates.span_realized
#print axioms GI.LogSquared.Coordinates.absolute_of_realized
#print axioms GI.LogSquared.Coordinates.Native.represented
#print axioms GI.LogSquared.Coordinates.Native.inner_represented
#print axioms GI.LogSquared.Coordinates.Native.absolute
#print axioms GI.LogSquared.Coordinates.Native.refine_iff
#print axioms GI.LogSquared.Coordinates.Native.residual
#print axioms GI.LogSquared.Coordinates.Native.vector_size
#print axioms GI.LogSquared.Coordinates.Native.original_dimension
#print axioms GI.LogSquared.Coordinates.Native.positive
#print axioms GI.LogSquared.Coordinates.Native.bounds
#print axioms GI.LogSquared.Coordinates.Native.lines
#print axioms GI.LogSquared.Coordinates.Native.stationary
#print axioms GI.LogSquared.Coordinates.Native.moving_iff
#print axioms GI.LogSquared.Coordinates.Native.retained
#print axioms GI.LogSquared.Coordinates.Native.generated
#print axioms GI.LogSquared.Coordinates.Native.short
#print axioms GI.LogSquared.Coordinates.Native.table_size
#print axioms GI.LogSquared.Coordinates.Native.outcome_some
#print axioms GI.LogSquared.Coordinates.Native.outcome_none
#print axioms GI.LogSquared.Coordinates.Realized.dual
#print axioms GI.LogSquared.Coordinates.Realized.square
#print axioms GI.LogSquared.Coordinates.Realized.transfer
#print axioms GI.LogSquared.Coordinates.Realized.fourth

#print axioms GI.LogSquared.Coordinates.Moving.invisible
#print axioms GI.LogSquared.Coordinates.LocalBudget.vector
#print axioms GI.LogSquared.Coordinates.LocalBudget.cheap
#print axioms GI.LogSquared.Coordinates.LocalBudget.defining
#print axioms GI.LogSquared.Coordinates.Native.copy_cost
#print axioms GI.LogSquared.Coordinates.Native.fourth_invisible
#print axioms GI.LogSquared.Coordinates.Native.invisible
#print axioms GI.LogSquared.Coordinates.Native.relative
#print axioms GI.LogSquared.Coordinates.Native.stable
#print axioms GI.LogSquared.Coordinates.Native.listable
#print axioms GI.LogSquared.Coordinates.Native.small_alt
#print axioms GI.LogSquared.Coordinates.Native.seven
#print axioms GI.LogSquared.Coordinates.Native.letter_exists
#print axioms GI.LogSquared.Coordinates.Native.letterMove_equiv
#print axioms GI.LogSquared.Coordinates.Native.letterMove_apply
#print axioms GI.LogSquared.Coordinates.Native.letterMove_one
#print axioms GI.LogSquared.Coordinates.Native.letterMove_mul
#print axioms GI.LogSquared.Coordinates.Native.letter_compat
#print axioms GI.LogSquared.Coordinates.Native.simple_invisible
#print axioms GI.LogSquared.Coordinates.Native.classify
#print axioms GI.LogSquared.Coordinates.Native.source_cost
#print axioms GI.LogSquared.Coordinates.Native.whole_cost
#print axioms GI.LogSquared.Coordinates.Refinement.send_scalar
#print axioms GI.LogSquared.Coordinates.Refinement.send_empty

#print axioms GI.LogSquared.Coordinates.TransitionIndex.one
#print axioms GI.LogSquared.Coordinates.TransitionIndex.inv
#print axioms GI.LogSquared.Coordinates.TransitionIndex.code_at
#print axioms GI.LogSquared.Coordinates.TransitionIndex.index_bound
#print axioms GI.LogSquared.Coordinates.Native.preserves_kernel
#print axioms GI.LogSquared.Coordinates.Native.allowed_cost
#print axioms GI.LogSquared.Coordinates.Native.kept_stable
#print axioms GI.LogSquared.Coordinates.Native.rep_cost

-- Native label stabilizers and conditional branch costs
#print axioms GI.LogSquared.Coordinates.Cutoff.card
#print axioms GI.LogSquared.Coordinates.Cutoff.capacity
#print axioms GI.LogSquared.Coordinates.Cutoff.fee
#print axioms GI.LogSquared.Coordinates.Cutoff.budget
#print axioms GI.LogSquared.Coordinates.Cutoff.slots_upper
#print axioms GI.LogSquared.Coordinates.Cutoff.threshold_lower
#print axioms GI.LogSquared.Coordinates.Cutoff.threshold_upper
#print axioms GI.LogSquared.Coordinates.Cutoff.threshold_square
#print axioms GI.LogSquared.Coordinates.Cutoff.width_square
#print axioms GI.LogSquared.Coordinates.Cutoff.expense
#print axioms GI.LogSquared.Coordinates.Native.letterPerm_conj
#print axioms GI.LogSquared.Coordinates.Native.letterPerm_inner
#print axioms GI.LogSquared.Coordinates.Native.letterPerm_full
#print axioms GI.LogSquared.Coordinates.Native.letterPerm_eq_one
#print axioms GI.LogSquared.Coordinates.Native.letterMove_stabilizer
#print axioms GI.LogSquared.Coordinates.Native.Row.stable_size
#print axioms GI.LogSquared.Coordinates.Native.Row.compressed
#print axioms GI.LogSquared.Coordinates.Native.Row.large_test
#print axioms GI.LogSquared.Coordinates.Native.Row.small_test
#print axioms GI.LogSquared.Coordinates.Native.Row.preserve
#print axioms GI.LogSquared.Coordinates.Native.Row.full
#print axioms GI.LogSquared.Coordinates.Native.Row.membership_iff
#print axioms GI.LogSquared.Coordinates.Native.Row.small_order
#print axioms GI.LogSquared.Coordinates.Native.Row.dimensions
#print axioms GI.LogSquared.Coordinates.Native.Row.count
#print axioms GI.LogSquared.Coordinates.Native.Row.retained
#print axioms GI.LogSquared.Coordinates.Native.Row.total
#print axioms GI.LogSquared.Coordinates.Native.Row.big_sum
#print axioms GI.LogSquared.Coordinates.Native.Row.big_count
#print axioms GI.LogSquared.Coordinates.Native.Row.light_count
#print axioms GI.LogSquared.Coordinates.Native.Row.light
#print axioms GI.LogSquared.Coordinates.Native.Row.light_fee
#print axioms GI.LogSquared.Coordinates.Native.Row.price
#print axioms GI.LogSquared.Coordinates.Native.Row.points
#print axioms GI.LogSquared.Coordinates.Native.Row.mass_bound
#print axioms GI.LogSquared.Coordinates.Native.Row.branch_bound
#print axioms GI.LogSquared.Coordinates.Native.Row.branch_kernel
#print axioms GI.LogSquared.Coordinates.Native.Row.capacity
#print axioms GI.LogSquared.Coordinates.Native.Row.total_weight
#print axioms GI.LogSquared.Coordinates.Native.Row.one_light
#print axioms GI.LogSquared.Coordinates.Native.Row.heavy
#print axioms GI.LogSquared.Coordinates.Native.Row.limit_mem
#print axioms GI.LogSquared.Coordinates.Native.Row.limit_kernel
#print axioms GI.LogSquared.Coordinates.Native.Row.combined
#print axioms GI.LogSquared.Coordinates.Native.model_at
#print axioms GI.LogSquared.Coordinates.Native.local_model
#print axioms GI.LogSquared.Coordinates.Native.Row.individual
#print axioms GI.LogSquared.Coordinates.Native.Row.heavy_cover
#print axioms GI.LogSquared.Coordinates.Native.Row.expense
#print axioms GI.LogSquared.Coordinates.Native.Row.expense_scaled
#print axioms GI.LogSquared.Coordinates.Native.sameAction_iff
#print axioms GI.LogSquared.Coordinates.Native.localCheck_iff
#print axioms GI.LogSquared.Coordinates.Native.allChecks_iff
#print axioms GI.LogSquared.Coordinates.Native.Row.test_iff
#print axioms GI.LogSquared.Coordinates.Native.Row.scan
#print axioms GI.LogSquared.Coordinates.RightCosets.distinct
#print axioms GI.LogSquared.Coordinates.RightCosets.count
#print axioms GI.LogSquared.Coordinates.RightCosets.output
#print axioms GI.LogSquared.Coordinates.RightCosets.mem_image
#print axioms GI.LogSquared.Coordinates.RightCosets.index
#print axioms GI.LogSquared.Coordinates.RightCosets.image
#print axioms GI.LogSquared.Coordinates.Native.first_top
#print axioms GI.LogSquared.Coordinates.Native.first_length
#print axioms GI.LogSquared.Coordinates.Native.invisible_cut
#print axioms GI.LogSquared.Coordinates.Native.cut_index
#print axioms GI.LogSquared.Coordinates.Native.searched
#print axioms GI.LogSquared.Coordinates.Genuine.closed
#print axioms GI.LogSquared.Coordinates.Genuine.translate
#print axioms GI.LogSquared.Coordinates.Native.branch_expense
#print axioms GI.LogSquared.Coordinates.Native.leaf
#print axioms GI.LogSquared.Coordinates.Genuine.gather
#print axioms GI.LogSquared.Coordinates.Genuine.reindex
#print axioms GI.LogSquared.Coordinates.MatchTable.numbered
#print axioms GI.LogSquared.Coordinates.Native.full
#print axioms GI.LogSquared.Coordinates.Native.localEntries

-- Lifted mixed comparisons and the genuine scalar correction
#print GI.LogSquared.Coordinates.LinearChart
#print GI.LogSquared.Coordinates.LinearLayout
#print GI.LogSquared.Coordinates.LineModel
#print GI.LogSquared.Coordinates.Native.Realization
#print GI.LogSquared.Coordinates.Native.ScalarResponses
#print axioms GI.LogSquared.Coordinates.Native.Row.admissible
#print axioms GI.LogSquared.Coordinates.Native.Row.underlying_perm
#print axioms GI.LogSquared.Coordinates.Native.Row.width_perm
#print axioms GI.LogSquared.Coordinates.Native.Row.stationary_block
#print axioms GI.LogSquared.Coordinates.TransitionIndex.same
#print axioms GI.LogSquared.Coordinates.OrbitTable.injective
#print axioms GI.LogSquared.Coordinates.OrbitTable.decode
#print axioms GI.LogSquared.Coordinates.Native.Row.atoms_actual
#print axioms GI.LogSquared.Coordinates.Native.Row.perm_actual
#print axioms GI.LogSquared.Coordinates.Native.Row.local_actual
#print axioms GI.LogSquared.Coordinates.Native.Row.listed
#print axioms GI.LogSquared.Coordinates.Native.Row.inside_top
#print axioms GI.LogSquared.Coordinates.Native.Row.joint_exact
#print axioms GI.LogSquared.Coordinates.Native.Row.joint_size
#print axioms GI.LogSquared.Coordinates.LinearChart.matrix_budget
#print axioms GI.LogSquared.Coordinates.LinearChart.sizes
#print axioms GI.LogSquared.Coordinates.LinearChart.binary_injective
#print axioms GI.LogSquared.Coordinates.SignedLetters.count
#print axioms GI.LogSquared.Coordinates.SignedLetters.faithful
#print axioms GI.LogSquared.Coordinates.LinearChart.small
#print axioms GI.LogSquared.Coordinates.LinearChart.defining
#print axioms GI.LogSquared.Coordinates.LinearChart.transport
#print axioms GI.LogSquared.Coordinates.LinearChart.order
#print axioms GI.LogSquared.Coordinates.Native.Row.alphabet_top
#print axioms GI.LogSquared.Coordinates.Native.Row.wholeChart
#print axioms GI.LogSquared.Coordinates.Native.Row.blockChart
#print axioms GI.LogSquared.Coordinates.LinearLayout.order
#print axioms GI.LogSquared.Coordinates.LinearLayout.degree
#print axioms GI.LogSquared.Coordinates.LinearLayout.total
#print axioms GI.LogSquared.Coordinates.ChartNumber.full
#print axioms GI.LogSquared.Coordinates.ChartNumber.complete
#print axioms GI.LogSquared.Coordinates.ChartNumber.faithful
#print axioms GI.LogSquared.Coordinates.ChartNumber.length
#print axioms GI.LogSquared.Coordinates.Native.Row.identical
#print axioms GI.LogSquared.Coordinates.Native.Row.mass_eq
#print axioms GI.LogSquared.Coordinates.Native.Row.charts
#print axioms GI.LogSquared.Coordinates.Native.Row.linear
#print axioms GI.LogSquared.Coordinates.LinearLayout.atlas
#print axioms GI.LogSquared.Coordinates.Atlas.read_encode
#print axioms GI.LogSquared.Coordinates.Atlas.pick_spec
#print axioms GI.LogSquared.Coordinates.Atlas.section_exact
#print axioms GI.LogSquared.Coordinates.Atlas.onto
#print axioms GI.LogSquared.Coordinates.Atlas.color_full
#print axioms GI.LogSquared.Coordinates.Atlas.single_kernel
#print axioms GI.LogSquared.Coordinates.Atlas.kernel_exact
#print axioms GI.LogSquared.Coordinates.Atlas.kernel_length
#print axioms GI.LogSquared.Coordinates.Atlas.raised_exact
#print axioms GI.LogSquared.Coordinates.Atlas.raised_length
#print axioms GI.LogSquared.Coordinates.Atlas.hits_exact
#print axioms GI.LogSquared.Coordinates.Atlas.faithful
#print axioms GI.LogSquared.Coordinates.Atlas.heavy_char
#print axioms GI.LogSquared.Coordinates.Atlas.size
#print axioms GI.LogSquared.Coordinates.Atlas.domain
#print axioms GI.LogSquared.Coordinates.Atlas.heavy_weight
#print axioms GI.LogSquared.Coordinates.Atlas.paired_exact
#print axioms GI.LogSquared.Coordinates.Atlas.paired_size
#print axioms GI.LogSquared.Coordinates.Native.Row.positive
#print axioms GI.LogSquared.Coordinates.Native.Row.rows_le_mass
#print axioms GI.LogSquared.Coordinates.Native.Row.available
#print axioms GI.LogSquared.Coordinates.Native.Row.inj
#print axioms GI.LogSquared.Coordinates.Native.Row.original_faithful
#print axioms GI.LogSquared.Coordinates.Native.Row.above_eq
#print axioms GI.LogSquared.Coordinates.Native.Row.above_size
#print axioms GI.LogSquared.Coordinates.Native.Row.degree_bound
#print axioms GI.LogSquared.Coordinates.Native.Row.degree_paid
#print axioms GI.LogSquared.Coordinates.Native.Row.restored
#print axioms GI.LogSquared.Coordinates.Native.Row.restored_size
#print axioms GI.LogSquared.Coordinates.Atlas.occupancy
#print axioms GI.LogSquared.Coordinates.Atlas.roster_length
#print axioms GI.LogSquared.Coordinates.Atlas.actual_length
#print axioms GI.LogSquared.Coordinates.Atlas.supports
#print axioms GI.LogSquared.Coordinates.LineModel.rescale
#print axioms GI.LogSquared.Coordinates.LineCorrection.subset
#print axioms GI.LogSquared.Coordinates.LineCorrection.Hit.scaled
#print axioms GI.LogSquared.Coordinates.LineCorrection.Hit.target_on_line
#print axioms GI.LogSquared.Coordinates.LineCorrection.Hit.on_line
#print axioms GI.LogSquared.Coordinates.LineCorrection.Hit.action
#print axioms GI.LogSquared.Coordinates.LineCorrection.Hit.target_eq
#print axioms GI.LogSquared.Coordinates.LineCorrection.Hit.one
#print axioms GI.LogSquared.Coordinates.LineCorrection.Hit.mul
#print axioms GI.LogSquared.Coordinates.LineCorrection.Hit.solvable
#print axioms GI.LogSquared.Coordinates.LineCorrection.Hit.dimension
#print axioms GI.LogSquared.Coordinates.LineCorrection.Hit.equation_iff
#print axioms GI.LogSquared.Coordinates.LineCorrection.zero_source
#print axioms GI.LogSquared.Coordinates.Native.has_atlas
#print axioms GI.LogSquared.Coordinates.Native.dimension_bound
#print axioms GI.LogSquared.Coordinates.Native.field_bound
#print axioms GI.LogSquared.Coordinates.ScalarRates.price
#print axioms GI.LogSquared.Coordinates.Native.combined_price
#print axioms GI.LogSquared.Coordinates.Native.corrected_leaf
#print axioms GI.LogSquared.Coordinates.Native.Row.actual
#print axioms GI.LogSquared.Coordinates.Native.Row.wholeRead
#print axioms GI.LogSquared.Coordinates.Native.Row.lightChart
#print axioms GI.LogSquared.Coordinates.Native.Row.scanBlocks
#print axioms GI.LogSquared.Coordinates.Native.Row.compare
#print axioms GI.LogSquared.Coordinates.Atlas.projection
#print axioms GI.LogSquared.Coordinates.Atlas.descend
#print axioms GI.LogSquared.Coordinates.Atlas.compare
#print axioms GI.LogSquared.Coordinates.Atlas.node
#print axioms GI.LogSquared.Coordinates.Atlas.pulled
#print axioms GI.LogSquared.Coordinates.Atlas.line
#print axioms GI.LogSquared.Coordinates.LineCorrection.recover
#print axioms GI.LogSquared.Coordinates.Native.Row.exactBranch
#print axioms GI.LogSquared.Coordinates.Native.branch
#print axioms GI.LogSquared.Coordinates.Native.corrected
#print axioms GI.LogSquared.Coordinates.Native.complete
#print axioms GI.LogSquared.Coordinates.Native.entries

-- Stationary comparisons and the assembled projective action
#print axioms GI.LogSquared.Coordinates.Native.letterKernel
#print axioms GI.LogSquared.Coordinates.Native.Row.observed_word
#print axioms GI.LogSquared.Coordinates.Native.Row.observed_factor
#print axioms GI.LogSquared.Coordinates.Native.Row.intact_word
#print axioms GI.LogSquared.Coordinates.CopyAction.atCopy_factor
#print axioms GI.LogSquared.Coordinates.CopyAction.atCopy_inverse
#print axioms GI.LogSquared.Coordinates.Native.models_stationary
#print axioms GI.LogSquared.Coordinates.Native.copy_factor
#print axioms GI.LogSquared.Coordinates.Native.Row.kept_factor
#print axioms GI.LogSquared.Coordinates.Native.Row.block_factor
#print axioms GI.LogSquared.Coordinates.Combine.keep_apply
#print axioms GI.LogSquared.Coordinates.Refinement.keep_apply
#print axioms GI.LogSquared.Coordinates.Refinement.keep_factor
#print axioms GI.LogSquared.Coordinates.Native.kept_move
#print axioms GI.LogSquared.Coordinates.Native.large_agrees
#print axioms GI.LogSquared.Coordinates.Native.place_injective
#print axioms GI.LogSquared.Coordinates.Native.place_step
#print axioms GI.LogSquared.Coordinates.Native.unchanged
#print axioms GI.LogSquared.Coordinates.Native.stationary_blocks
#print axioms GI.LogSquared.Coordinates.Native.stationary_chart
#print axioms GI.LogSquared.Coordinates.Native.lines_preserved
#print axioms GI.LogSquared.Coordinates.Native.number_place
#print axioms GI.LogSquared.Coordinates.Native.lines_out
#print axioms GI.LogSquared.Coordinates.Native.outside
#print axioms GI.LogSquared.Coordinates.Native.prior_out
#print axioms GI.LogSquared.Coordinates.Native.pin_agrees
#print axioms GI.LogSquared.Coordinates.SlotModel.factor
#print axioms GI.LogSquared.Coordinates.WholeShift.matches_all
#print axioms GI.LogSquared.Coordinates.Native.compare_pinned
#print axioms GI.LogSquared.Coordinates.Native.matches_image
#print axioms GI.LogSquared.Coordinates.SlotModel.scheme
#print axioms GI.LogSquared.Coordinates.Native.finite_slot
#print axioms GI.LogSquared.Coordinates.Native.extension_size
#print axioms GI.LogSquared.Coordinates.Native.realized_leaf
#print axioms GI.LogSquared.Coordinates.Native.letterExtension
#print axioms GI.LogSquared.Coordinates.Native.Row.observed
#print axioms GI.LogSquared.Coordinates.Native.Row.keptAction
#print axioms GI.LogSquared.Coordinates.Native.Row.onBlock
#print axioms GI.LogSquared.Coordinates.Native.lineField
#print axioms GI.LogSquared.Coordinates.Native.pinned
#print axioms GI.LogSquared.Coordinates.Native.tensorAt
#print axioms GI.LogSquared.Coordinates.SlotModel.action
#print axioms GI.LogSquared.Coordinates.SlotModel.package
#print axioms GI.LogSquared.Coordinates.Native.basisAt
#print axioms GI.LogSquared.Coordinates.Native.extensionAt
#print axioms GI.LogSquared.Coordinates.Native.supplied
