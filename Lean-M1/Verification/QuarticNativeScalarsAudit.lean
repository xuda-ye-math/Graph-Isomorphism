import GIMachine.Quartic.Affine.Scalars.Visible

/-!
# Arithmetic in the native field from the displayed prime-field data

The chief series identifies the coefficient field. Its ordering and its
operation table require no input beyond the data of the affine module.
-/

open GI.Vector.Affine.Frame
open GI.RAM.First.Quartic.Inflation.Affine

#print axioms Chief.scalars_apply
#print axioms Chief.scalarBasis_apply
#print axioms Chief.scalarDegree_mul
#print axioms GI.RAM.Quartic.Nonunit.Visible.transport
#print axioms Data.scalarBasis
#print axioms Data.scalarMatrix
#print axioms Data.scalarEval
