import Isomorphism.FPT

/-!
# Axiom audit of the fixed-label execution and the final application
-/

open GI.RAM.First.Quartic.Inflation.Affine.Terminal

#check MixedMatrix.transfer
#check Point.agrees_fourth
#check Shown.fromAmbient
#check Shown.exactFixed
#check fixed_visible
#check GI.fpt_of_cfsg

#print axioms GI.Vector.Affine.Frame.Chief.independent_solution_projection
#print axioms Shown.matrices
#print axioms Shown.fromAmbient
#print axioms Shown.exactFixed
#print axioms MixedMatrix.transfer
#print axioms MixedMatrix.projective
#print axioms Point.agrees_fourth
#print axioms fixed_visible
#print axioms GI.fpt_of_cfsg
