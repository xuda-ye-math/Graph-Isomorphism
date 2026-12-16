import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Ordered
import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Reorder

/-!
# The computed order and the abstract local table

These are separate interface tests. A complete fourth-power program
must provide the normalized matrices, put the slot lists together and
execute the requested comparisons.
-/

open GI.Vector.Coordinates.Decompose.Effective
open GI.Vector.Affine.Frame.Coordinate

#check Spectrum.ordered_plane
#print axioms Spectrum.plane_lines
#print axioms Spectrum.ordered_plane
#print axioms Chart.reordered_stab
#print axioms Chart.reordered_mover
#print axioms Chart.reorderedLocal_shift
#print axioms LocalTable.reordered_matrix
