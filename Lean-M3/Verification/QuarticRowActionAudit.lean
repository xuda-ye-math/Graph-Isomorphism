import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.RowAction
import GIMachine.Quartic.Affine.Labels.Radix

/-!
# Exact ordering of the nonmoving positions and all row labels
-/

open GI.Vector.Affine.Frame GI.Vector.Coordinates.Decompose.Effective
open GI.RAM.Quartic

#print axioms Sublist.values
#print axioms Chief.lineSlots_spec
#print axioms Chief.factorSlots_spec
#print axioms Chief.planeRows_length
#print axioms Chief.testLine_spec
#print axioms read_digit
#print axioms Radix.size
#print axioms Radix.suffix
#print axioms Radix.digit
#print axioms Chief.lineRows_bound
#print axioms Chief.spectral_count
#print axioms Chief.spectral_image
