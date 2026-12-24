import GITheory.LogSquared.Models.NaturalCover
import GITheory.LogSquared.Models.PolarScan

/-!
# Classical alternatives and recognition against explicit quotient tables

Candidate fields, matrix families, central tables and the matching search
are constructed here. A bit RAM implementation and its price are separate.
-/

set_option autoImplicit false

#print GI.LogSquared.Models.Large
#print GI.LogSquared.Models.Sizes
#print GI.LogSquared.Models.Cheap
#print GI.LogSquared.Models.Seeded
#print GI.LogSquared.Models.Complete
#print GI.LogSquared.Models.Hit
#print GI.LogSquared.Models.Located
#print GI.LogSquared.Models.Verified
#print GI.LogSquared.Models.Certified
#print GI.LogSquared.Models.Checked
#print GI.LogSquared.Models.CoverFacts
#print GI.LogSquared.Models.Ready
#print GI.LogSquared.Models.ScalarModel
#print GI.LogSquared.Models.CrossLines
#check GI.LogSquared.Models.scan_ready
#check GI.LogSquared.Models.Ready.lines
#check GI.LogSquared.Models.scan_spec
#check GI.LogSquared.Models.search
#check GI.LogSquared.Models.recognition
#print axioms GI.Simple.IndexPays.extend
#print axioms GI.Height.OuterBudget.Quad.odd_characteristic_two

#print axioms GI.LogSquared.Models.Checked.equiv
#print axioms GI.LogSquared.Models.Certified.sizes
#print axioms GI.LogSquared.Models.accepted

#print axioms GI.LogSquared.Models.success
#print axioms GI.LogSquared.Models.miss

#print axioms GI.LogSquared.Models.asUnit_ok
#print axioms GI.LogSquared.Models.gl_size
#print axioms GI.LogSquared.Models.sl_size

#print axioms GI.LogSquared.Models.arrays_all
#print axioms GI.LogSquared.Models.arrays_size
#print axioms GI.LogSquared.Models.Sizes.arrays
#print axioms GI.LogSquared.Models.quadratic_apply
#print axioms GI.LogSquared.Models.quadratic_all

#print axioms GI.LogSquared.Models.isometry_map
#print axioms GI.LogSquared.Models.change_basis
#print axioms GI.LogSquared.Models.polar_basis
#print axioms GI.LogSquared.Models.polar_model

#print axioms GI.LogSquared.Models.PowerCode.choose_valid
#print axioms GI.LogSquared.Models.PowerCode.selected_valid
#print axioms GI.LogSquared.Models.PowerCode.size

#print axioms GI.LogSquared.Models.lists_size
#print axioms GI.LogSquared.Models.lists_mem
#print axioms GI.LogSquared.Models.mem_conjugates
#print axioms GI.LogSquared.Models.conjugates_size
#print axioms GI.LogSquared.Models.Shape.mem


#print axioms GI.LogSquared.Models.run_iff
#print axioms GI.LogSquared.Models.accepts_iff

#print axioms GI.LogSquared.Models.paired_seed
#print axioms GI.LogSquared.Models.root_cheap
#print axioms GI.LogSquared.Models.classical_seed
#print axioms GI.LogSquared.Models.models_and_seed

#print axioms GI.LogSquared.Models.central_all
#print axioms GI.LogSquared.Models.central_length
#print axioms GI.LogSquared.Models.compare_sound
#print axioms GI.LogSquared.Models.compare_complete

#print axioms GI.LogSquared.Models.CoverFacts.sp_ladder

#print axioms GI.LogSquared.Models.CoverTable.length
#print axioms GI.LogSquared.Models.CoverTable.central_iff
#print axioms GI.LogSquared.Models.CoverTable.sound
#print axioms GI.LogSquared.Models.CoverTable.found

#print axioms GI.LogSquared.Models.linear_cross
#print axioms GI.LogSquared.Models.orthogonal_cross

#print axioms GI.LogSquared.Models.CoverTable.result_spec
#print axioms GI.LogSquared.Models.CoverTable.result_some

#print axioms GI.LogSquared.Models.extend_injective
#print axioms GI.LogSquared.Models.pad
#print axioms GI.LogSquared.Models.diagonal_injective
#print axioms GI.LogSquared.Models.from_linear

#print axioms GI.LogSquared.Models.linear
#print axioms GI.LogSquared.Models.symplectic

#print axioms GI.LogSquared.Models.dispatched

#print axioms GI.LogSquared.Models.carry_closure
#print axioms GI.LogSquared.Models.matrix_change
#print axioms GI.LogSquared.Models.equivalent
#print axioms GI.LogSquared.Models.entry_eq
#print axioms GI.LogSquared.Models.entry_vector

#print axioms GI.LogSquared.Models.classical_cases
#print axioms GI.LogSquared.Models.families
#print axioms GI.LogSquared.Models.forced_model

#print axioms GI.LogSquared.Models.project_spec
#print axioms GI.LogSquared.Models.mem_fiber
#print axioms GI.LogSquared.Models.project_lift

#print axioms GI.LogSquared.Models.Hit.equiv
#print axioms GI.LogSquared.Models.Hit.move
#print axioms GI.LogSquared.Models.Located.move
#print axioms GI.LogSquared.Models.Sizes.move
#print axioms GI.LogSquared.Models.any_field

#print axioms GI.LogSquared.Models.PowerCode.testField_iff
#print axioms GI.LogSquared.Models.PowerCode.Valid.cancel

#print axioms GI.LogSquared.Models.PowerCode.valid_basis
#print axioms GI.LogSquared.Models.PowerCode.valid_exists


#print axioms GI.LogSquared.Models.trials_size
#print axioms GI.LogSquared.Models.graph_closure
#print axioms GI.LogSquared.Models.trials_complete

#print axioms GI.LogSquared.Models.identify_sound
#print axioms GI.LogSquared.Models.identify_none
#print axioms GI.LogSquared.Models.recognition

#print axioms GI.LogSquared.Models.inner_pull
#print axioms GI.LogSquared.Models.prime_ne
#print axioms GI.LogSquared.Models.full_spanning

#print axioms GI.LogSquared.Models.field_order
#print axioms GI.LogSquared.Models.fixed_power
#print axioms GI.LogSquared.Models.star_or_self
#print axioms GI.LogSquared.Models.unitary_field

#print axioms GI.LogSquared.Models.isometry_cross
#print axioms GI.LogSquared.Models.symplectic_cross
#print axioms GI.LogSquared.Models.unitary_cross

#print axioms GI.LogSquared.Models.hit
#print axioms GI.LogSquared.Models.locate
#print axioms GI.LogSquared.Models.search

#print axioms GI.LogSquared.Models.map_gram
#print axioms GI.LogSquared.Models.map_sp
#print axioms GI.LogSquared.Models.map_su

#print axioms GI.LogSquared.Models.map_value
#print axioms GI.LogSquared.Models.polar_regular
#print axioms GI.LogSquared.Models.map_isometries
#print axioms GI.LogSquared.Models.map_omega

#print axioms GI.LogSquared.Models.MatrixCover.size
#print axioms GI.LogSquared.Models.Decoded.winner
#print axioms GI.LogSquared.Models.Decoded.readout
#print axioms GI.LogSquared.Models.Decoded.onto
#print axioms GI.LogSquared.Models.Decoded.central
#print axioms GI.LogSquared.Models.Decoded.lookup
#print axioms GI.LogSquared.Models.subgroupMatrix
#print axioms GI.LogSquared.Models.linearMatrix
#print axioms GI.LogSquared.Models.ScalarModel.matrix
#print axioms GI.LogSquared.Models.fieldModel
#print axioms GI.LogSquared.Models.Ready.readCover
#print axioms GI.LogSquared.Models.subgroup_cover
#print axioms GI.LogSquared.Models.linear_cover

#print axioms GI.LogSquared.Models.matrix_equiv
#print axioms GI.LogSquared.Models.sp_equiv
#print axioms GI.LogSquared.Models.su_equiv

#print axioms GI.LogSquared.Models.paired_spans
#print axioms GI.LogSquared.Models.matrix_readout
#print axioms GI.LogSquared.Models.matrix_output

#print axioms GI.LogSquared.Models.preserves_iff
#print axioms GI.LogSquared.Models.omega_value
#print axioms GI.LogSquared.Models.subgroup_size

#print axioms GI.LogSquared.Models.change_cover
#print axioms GI.LogSquared.Models.characteristic
#print axioms GI.LogSquared.Models.Large.named

#print axioms GI.LogSquared.Models.ScalarModel.cover
#print axioms GI.LogSquared.Models.of_field
#print axioms GI.LogSquared.Models.Ready.natural
#print axioms GI.LogSquared.Models.NaturalCover.length

#print axioms GI.LogSquared.Models.orthogonal_sizes
#print axioms GI.LogSquared.Models.orthogonal_case

#print axioms GI.LogSquared.Models.from_derived

#print axioms GI.LogSquared.Models.Fits.box
#print axioms GI.LogSquared.Models.mem_parameters
#print axioms GI.LogSquared.Models.parameter_count
#print axioms GI.LogSquared.Models.Sizes.parameter

#print axioms GI.LogSquared.Models.polar_output

#print axioms GI.LogSquared.Models.polar_iff
#print axioms GI.LogSquared.Models.polarTest_iff
#print axioms GI.LogSquared.Models.formCandidates_spec

#print axioms GI.LogSquared.Models.PowerCode.words_all
#print axioms GI.LogSquared.Models.PowerCode.words_length
#print axioms GI.LogSquared.Models.PowerCode.storeVector_eq
#print axioms GI.LogSquared.Models.PowerCode.coord_unit
#print axioms GI.LogSquared.Models.PowerCode.coord_column
#print axioms GI.LogSquared.Models.PowerCode.coord_step
#print axioms GI.LogSquared.Models.PowerCode.coord_power
#print axioms GI.LogSquared.Models.PowerCode.coord_product

#print axioms GI.LogSquared.Models.test_iff
#print axioms GI.LogSquared.Models.read_graph
#print axioms GI.LogSquared.Models.test_graph

#print axioms GI.LogSquared.Models.recovered_sp
#print axioms GI.LogSquared.Models.recovered_su
#print axioms GI.LogSquared.Models.recovered_omega

#print axioms GI.LogSquared.Models.forgetName_bijective
#print axioms GI.LogSquared.Models.rename_conj
#print axioms GI.LogSquared.Models.rename_inner
#print axioms GI.LogSquared.Models.absolute_rename
#print axioms GI.LogSquared.Models.original_lines

#print axioms GI.LogSquared.Models.renameGenerators_top
#print axioms GI.LogSquared.Models.sl_readout

#print axioms GI.LogSquared.Models.catalogue_center
#print axioms GI.LogSquared.Models.omegaCoords_apply
#print axioms GI.LogSquared.Models.polar_center

#print axioms GI.LogSquared.Models.selected
#print axioms GI.LogSquared.Models.scan_none
#print axioms GI.LogSquared.Models.scan_spec

#print axioms GI.LogSquared.Models.attempt_eq
#print axioms GI.LogSquared.Models.scan_eq
#print axioms GI.LogSquared.Models.block_length
#print axioms GI.LogSquared.Models.roster_length

#print axioms GI.LogSquared.Models.short_seed
#print axioms GI.LogSquared.Models.linear_seed

#print axioms GI.LogSquared.Models.select_sound
#print axioms GI.LogSquared.Models.Located.accepted
#print axioms GI.LogSquared.Models.select_complete

#print axioms GI.LogSquared.Models.scan_ready
#print axioms GI.LogSquared.Models.Ready.cross
#print axioms GI.LogSquared.Models.Ready.lines

#print axioms GI.LogSquared.Models.trim
#print axioms GI.LogSquared.Models.class_image
#print axioms GI.LogSquared.Models.Shape.map

#print axioms GI.LogSquared.Models.shear_add
#print axioms GI.LogSquared.Models.shear_central
#print axioms GI.LogSquared.Models.shear_injective
#print axioms GI.LogSquared.Models.shear_order

#print axioms GI.LogSquared.Models.pull_center
#print axioms GI.LogSquared.Models.quotient
#print axioms GI.LogSquared.Models.double_degree
#print axioms GI.LogSquared.Models.from_block

#print axioms GI.LogSquared.Models.bounded
#print axioms GI.LogSquared.Models.square_field
#print axioms GI.LogSquared.Models.exceptional
#print axioms GI.LogSquared.Models.sporadic

#print axioms GI.LogSquared.Models.mem_tags
#print axioms GI.LogSquared.Models.tags_count

#print axioms GI.LogSquared.Models.volume_mono
#print axioms GI.LogSquared.Models.relationCount_le
#print axioms GI.LogSquared.Models.tagCount_le
#print axioms GI.LogSquared.Models.countAt_le
#print axioms GI.LogSquared.Models.all_relations

#print axioms GI.LogSquared.Models.Trial.fits
#print axioms GI.LogSquared.Models.try_sound
#print axioms GI.LogSquared.Models.try_complete

#print axioms GI.LogSquared.Models.unitary_sizes
#print axioms GI.LogSquared.Models.unitary_case

#print axioms GI.LogSquared.Models.batch_size
#print axioms GI.LogSquared.Models.heads_size
#print axioms GI.LogSquared.Models.tails_size
#print axioms GI.LogSquared.Models.candidates_size
#print axioms GI.LogSquared.Models.paired_candidates
#print axioms GI.LogSquared.Models.SmallCentralKernel
#print axioms GI.LogSquared.Models.SmallCentralKernel.change
#print axioms GI.LogSquared.Models.PolarFacts
#print axioms GI.LogSquared.Models.standard_center
#print axioms GI.LogSquared.Models.polar_transport
#print axioms GI.LogSquared.Models.joinTail
#print axioms GI.LogSquared.Models.joinTail_value
#print axioms GI.LogSquared.Models.tail_coordinates
#print axioms GI.LogSquared.Models.line_value
#print axioms GI.LogSquared.Models.line_regular
#print axioms GI.LogSquared.Models.line_kernel
#print axioms GI.LogSquared.Models.split_kernel
#print axioms GI.LogSquared.Models.binary_value
#print axioms GI.LogSquared.Models.minus_kernel
#print axioms GI.LogSquared.Models.polar_kernel
#print axioms GI.LogSquared.Models.Certified.polar_four
#print axioms GI.LogSquared.Models.Ready.polar_four
