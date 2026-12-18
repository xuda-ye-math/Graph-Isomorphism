import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Ambient

/-!
# Ambient tests for the specified native table

The group action has the right-action orientation. These equalities
identify the tests, without assuming a program for the projectors.
-/

open GI.Vector.Affine.Frame GI.Vector.Coordinates

#print axioms Family.Sections.distinct
#print axioms Family.Sections.move_iff
#print axioms Join.Quartic.sections_eq
#print axioms Chief.projector_idem
#print axioms Chief.projector_orthogonal
#print axioms Chief.projector_action
#print axioms Chief.projector_read
