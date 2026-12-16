import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.BasisChoice
import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.RefinedLines

/-!
# The displayed construction and its two changes of interface

The statements expose the coordinate data, the kernel inclusion, and
the exact correspondence of matrix cells. There is no time assertion
for computing these inputs.
-/

open GI.Vector.Affine.Frame

#print axioms Coordinate.Chart.Action.LocalModel.inBasis_basis
#print axioms Coordinate.Chart.Action.LocalModel.inBasis_respects
#check Chief.displayedTable
#check Chief.orderedTable
#print axioms Coordinate.LocalTable.widenField_matrix
#print axioms Coordinate.LocalTable.reordered_kernel
#print axioms Chief.lines_possible
#print axioms Chief.native_width
#print axioms Chief.displayedTable
#print axioms Chief.orderedTable_matrix

#print axioms GI.Vector.Coordinates.ProjectiveImage.test_scalar
#print axioms GI.Vector.Coordinates.ProjectiveImage.test_unique
#print axioms GI.Vector.Coordinates.ProjectiveImage.action_basis
#print axioms GI.Vector.Coordinates.TensorMotion.localSlot_basis
#print axioms GI.Vector.Coordinates.Join.Quartic.displayedRelative_basis

#print axioms Chief.refineLines_order
#print axioms Chief.slot_scale
