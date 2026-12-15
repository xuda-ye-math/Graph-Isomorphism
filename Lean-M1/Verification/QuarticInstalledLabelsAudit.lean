import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Columns.Read
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Installed
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Relative
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Cells

/-!
# One ordered grid and its two consumers

The count and the list of permutations require no input program.
The two displayed applications still assume the fixed-label reply.
-/

namespace GI.Verification.OrderedGrid

open GI.Vector.Affine.Frame
open GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.Quartic.Columns

theorem direct (h : Terminal.FixedVisible) : Terminal.Renders :=
  Terminal.render h Terminal.labels_visible

theorem relative (h : Terminal.FixedVisible) : Terminal.RelativeRenders :=
  Terminal.Renders.relative (direct h)

#print axioms GI.FiniteAlgebra.SplitColumns.spans
#print axioms GI.FiniteAlgebra.SplitColumns.entry
#print axioms GI.RAM.Quartic.Columns.read
#print axioms GI.RAM.Quartic.Columns.write
#print axioms GI.RAM.Quartic.Columns.chart
#print axioms GI.RAM.Quartic.Columns.quotient
#print axioms GI.RAM.Quartic.Columns.Vector.transform
#print axioms GI.RAM.Quartic.Columns.sectionRow
#print axioms GI.RAM.Quartic.Columns.coordinate
#print axioms GI.RAM.Quartic.Columns.compressed
#print axioms Chief.block_diagonal
#print axioms Chief.based_chart
#print axioms Chief.actualTable_fixed
#print axioms Chief.actual_perm
#print axioms Chief.actual_matrix
#print axioms ChiefScan.Layers.columnChart
#print axioms ChiefScan.Layers.labelDimension
#print axioms ChiefScan.Layers.powerCoordinate
#print axioms ChiefScan.Layers.compressedCoordinate
#print axioms GI.RAM.First.Align.onList_project
#print axioms Terminal.labels_visible
#print axioms direct
#print axioms relative

end GI.Verification.OrderedGrid
