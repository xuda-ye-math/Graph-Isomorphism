import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.NativeData

/-!
# Coordinates from the two ordered slot lists

These statements concern the coordinate construction. The RAM must still
produce both lists and the native field and line data.
-/

open GI.Vector.Coordinates.Decomposition.Scheme
open GI.Vector.Coordinates.Join.Quartic
open GI.Vector.Affine.Frame

#print axioms OrderedSlots.listed
#print axioms OrderedSlots.width_eq
#print axioms OrderedSlots.vector
#print axioms OrderedSlots.matrix
#print axioms moving_basis
#print axioms line_basis
#print axioms Chief.nativeSlots
#print axioms Chief.nativeData
