import Isomorphism.LogSquared.ExplicitExact
import GIReduce.LogSquared.Explicit.Exports
import GIReduce.LogSquared.Coordinates.LightPath

/-!
# Downstream interfaces for excluded subdivisions

The three tags share a matching dialogue. Exact calls price the abstract
trace conditionally and require the two structural services and the
string theorem. The uniform bit program remains a target.
-/

set_option autoImplicit false

open GI.LogSquared.Explicit
#print Request
#print Request.solutions
#print Complete
#print input
#print size
#print Bound
#print Uniform
#check Bound.from_chain
#check Complete.success
#check Request.representable
#check singleton_table
#check missing_denominator
#check missing_kernel
#check strings_complete
#check GI.LogSquared.Models.Ready.prime_dvd
open GI.LogSquared.Coordinates.Native
#print slotProduct
#check Row.combined_before_source
#check PreSource.searched
#check light_cost_by_dimension
#check Row.all_light
#print PreSource.LightTypes
#print PreSource.LightReplies
#check PreSource.coprime_leaf
#print Nonmodular.Compare
#print Nonmodular.power
#check Nonmodular.all_cosets
#check Nonmodular.table
#check Row.narrow_size
#print Row.thinRequest
#print Nonmodular.Tests
#check Nonmodular.along_path

#print axioms GI.LogSquared.Explicit.Reply
#print axioms GI.LogSquared.Explicit.Complete
#print axioms GI.LogSquared.Explicit.Complete.project
#print axioms GI.LogSquared.Explicit.Complete.empty
#print axioms GI.LogSquared.Explicit.Complete.success
#print axioms GI.LogSquared.Explicit.Complete.coset
#print axioms GI.LogSquared.Explicit.intersection
#print axioms GI.LogSquared.Explicit.projected
#print axioms GI.LogSquared.Explicit.close
#print axioms GI.LogSquared.Explicit.close_exact
#print axioms GI.LogSquared.Explicit.close_correct
#print axioms GI.LogSquared.Explicit.internal
#print axioms GI.LogSquared.Explicit.internal_correct
#print axioms GI.LogSquared.Explicit.Request.ternary
#print axioms GI.LogSquared.Explicit.Request.representable
#print axioms GI.LogSquared.Explicit.singleton_table
#print axioms GI.LogSquared.Explicit.missing_denominator
#print axioms GI.LogSquared.Explicit.missing_kernel
#print axioms GI.LogSquared.Explicit.ambient
#print axioms GI.LogSquared.Explicit.output
#print axioms GI.LogSquared.Explicit.output_exact
#print axioms GI.LogSquared.Explicit.images
#print axioms GI.LogSquared.Explicit.body
#print axioms GI.LogSquared.Explicit.input
#print axioms GI.LogSquared.Explicit.size
#print axioms GI.LogSquared.Explicit.Bound
#print axioms GI.LogSquared.Explicit.Uniform
#print axioms GI.LogSquared.Explicit.Bound.from_chain
#print axioms GI.LogSquared.Explicit.Request.rows
#print axioms GI.LogSquared.Explicit.Request.solutions
#print axioms GI.LogSquared.Explicit.strings_as_table
#print axioms GI.LogSquared.Explicit.strings_complete
#print axioms GI.LogSquared.Explicit.strings_empty
#print axioms GI.LogSquared.Explicit.numbered
#print axioms GI.LogSquared.Explicit.cell
#print axioms GI.LogSquared.Explicit.cell_bound
#print axioms GI.LogSquared.Explicit.cell_exact
#print axioms GI.LogSquared.Explicit.asTable
#print axioms GI.LogSquared.Explicit.asTable_correct
#print axioms GI.LogSquared.Models.block_dvd
#print axioms GI.LogSquared.Models.linear_dvd
#print axioms GI.LogSquared.Models.derived_dvd
#print axioms GI.LogSquared.Models.PairedWitness
#print axioms GI.LogSquared.Models.PairedWitness.divides
#print axioms GI.LogSquared.Models.linear_block
#print axioms GI.LogSquared.Models.derived_block
#print axioms GI.LogSquared.Models.unitary_block
#print axioms GI.LogSquared.Models.orthogonal_block
#print axioms GI.LogSquared.Models.block_sp
#print axioms GI.LogSquared.Models.block_su
#print axioms GI.LogSquared.Models.block_omega
#print axioms GI.LogSquared.Models.Certified.field_block
#print axioms GI.LogSquared.Models.unitary_dvd
#print axioms GI.LogSquared.Models.orthogonal_dvd
#print axioms GI.LogSquared.Models.divisor_sp
#print axioms GI.LogSquared.Models.divisor_su
#print axioms GI.LogSquared.Models.divisor_omega
#print axioms GI.LogSquared.Models.Certified.field_dvd
#print axioms GI.LogSquared.Models.Ready.prime_dvd
#print axioms GI.LogSquared.Coordinates.Native.slotProduct
#print axioms GI.LogSquared.Coordinates.Native.allowed_cost_before_source
#print axioms GI.LogSquared.Coordinates.Native.Row.combined_before_source
#print axioms GI.LogSquared.Coordinates.Native.Row.expense_before_source
#print axioms GI.LogSquared.Coordinates.Native.Row.expense_before_source_scaled
#print axioms GI.LogSquared.Coordinates.Native.slot_dvd
#print axioms GI.LogSquared.Coordinates.Native.exclude_model
#print axioms GI.LogSquared.Coordinates.Native.trivial_retained
#print axioms GI.LogSquared.Coordinates.Native.Row.all_light
#print axioms GI.LogSquared.Coordinates.Native.PreSource.of_slots
#print axioms GI.LogSquared.Coordinates.Native.PreSource.combined
#print axioms GI.LogSquared.Coordinates.Native.PreSource.searched
#print axioms GI.LogSquared.Coordinates.Native.PreSource.price
#print axioms GI.LogSquared.Coordinates.Native.PreSource.branch_price
#print axioms GI.LogSquared.Coordinates.Native.PreSource.ready
#print axioms GI.LogSquared.Coordinates.Native.PreSource.chartsAt
#print axioms GI.LogSquared.Coordinates.Native.PreSource.supplied
#print axioms GI.LogSquared.Coordinates.Native.PreSource.Requests
#print axioms GI.LogSquared.Coordinates.Native.PreSource.solve
#print axioms GI.LogSquared.Coordinates.Native.PreSource.entries
#print axioms GI.LogSquared.Coordinates.Native.PreSource.leaf
#print axioms GI.LogSquared.Coordinates.Native.slotProduct_le
#print axioms GI.LogSquared.Coordinates.Native.PreSource.LightTypes
#print axioms GI.LogSquared.Coordinates.Native.PreSource.light_types
#print axioms GI.LogSquared.Coordinates.Native.PreSource.LightReplies
#print axioms GI.LogSquared.Coordinates.Native.PreSource.from_light
#print axioms GI.LogSquared.Coordinates.Native.PreSource.coprime_leaf
#print axioms GI.LogSquared.Coordinates.Native.slots_power
#print axioms GI.LogSquared.Coordinates.Native.lightCharge
#print axioms GI.LogSquared.Coordinates.Native.light_cost
#print axioms GI.LogSquared.Coordinates.Native.light_cost_by_dimension
#print axioms GI.LogSquared.Coordinates.Native.Nonmodular.radius
#print axioms GI.LogSquared.Coordinates.Native.Nonmodular.available
#print axioms GI.LogSquared.Coordinates.Native.Nonmodular.allowanceAt
#print axioms GI.LogSquared.Coordinates.Native.Nonmodular.totalAt
#print axioms GI.LogSquared.Coordinates.Native.Nonmodular.all_cosets
#print axioms GI.LogSquared.Coordinates.Native.Nonmodular.generated
#print axioms GI.LogSquared.Coordinates.Native.Nonmodular.ticketAt
#print axioms GI.LogSquared.Coordinates.Native.Nonmodular.Compare
#print axioms GI.LogSquared.Coordinates.Native.Nonmodular.one
#print axioms GI.LogSquared.Coordinates.Native.Nonmodular.rowCost
#print axioms GI.LogSquared.Coordinates.Native.Nonmodular.solve
#print axioms GI.LogSquared.Coordinates.Native.Nonmodular.power
#print axioms GI.LogSquared.Coordinates.Native.Nonmodular.polynomial
#print axioms GI.LogSquared.Coordinates.Native.Nonmodular.entries
#print axioms GI.LogSquared.Coordinates.Native.Nonmodular.table
#print axioms GI.Vector.Affine.Frame.Restriction.image_dvd
#print axioms GI.Vector.Affine.Frame.Restriction.coprime_image
#print axioms GI.Vector.Affine.Frame.Restriction.child_dimension
#print axioms GI.Vector.Affine.Frame.Restriction.child_weight
#print axioms GI.LogSquared.Coordinates.LinearLayout.shrink
#print axioms GI.LogSquared.Coordinates.Atlas.same_solutions
#print axioms GI.LogSquared.Coordinates.Atlas.reprice
#print axioms GI.LogSquared.Coordinates.Native.Row.light_domain
#print axioms GI.LogSquared.Coordinates.Native.Row.narrow
#print axioms GI.LogSquared.Coordinates.Native.Row.narrow_size
#print axioms GI.LogSquared.Coordinates.Native.Row.thinRequest
#print axioms GI.LogSquared.Coordinates.Native.Row.fullReply
#print axioms GI.LogSquared.Coordinates.Native.Nonmodular.lightTest
#print axioms GI.LogSquared.Coordinates.Native.Nonmodular.Tests
#print axioms GI.LogSquared.Coordinates.Native.Nonmodular.reuse
#print axioms GI.LogSquared.Coordinates.Native.Nonmodular.along_path
#print axioms GI.LogSquared.Explicit.cells
#print axioms GI.LogSquared.Explicit.lifted
#print axioms GI.LogSquared.Explicit.lifted_exact
#print axioms GI.LogSquared.Explicit.lifted_visible
#print axioms GI.LogSquared.Explicit.lifted_short
#print axioms GI.LogSquared.Explicit.still
#print axioms GI.LogSquared.Explicit.twoCells
#print axioms GI.LogSquared.Explicit.diagonal
#print axioms GI.LogSquared.Explicit.pair_law
#check GI.LogSquared.Explicit.pair_exact
#print axioms GI.LogSquared.Explicit.pair_exact
#print axioms GI.LogSquared.Explicit.Prepared
#print axioms GI.LogSquared.Explicit.prepare
#print axioms GI.LogSquared.Explicit.ready_correct
#print axioms GI.LogSquared.Explicit.generator_size
#print axioms GI.LogSquared.Explicit.presentation
#check GI.LogSquared.Explicit.ready_size
#print axioms GI.LogSquared.Explicit.ready_size
#print axioms GI.LogSquared.Explicit.hint
#print axioms GI.LogSquared.Explicit.play
#check GI.LogSquared.Explicit.play_correct
#print axioms GI.LogSquared.Explicit.play_correct
#check GI.LogSquared.Explicit.play_shape
#print axioms GI.LogSquared.Explicit.play_shape
#print axioms GI.LogSquared.Explicit.play_total
#print axioms GI.LogSquared.Explicit.result
#print axioms GI.LogSquared.Explicit.charge
#print axioms GI.LogSquared.Explicit.result_complete
#check GI.LogSquared.Explicit.from_passes
#print axioms GI.LogSquared.Explicit.from_passes
#check GI.LogSquared.Explicit.exact_calls
#print axioms GI.LogSquared.Explicit.exact_calls
