import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Prices
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Restore.Call

/-!
# The scalar recovery task at an installed chart coordinate
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.Primitive
open GI.Vector.Affine.Frame.Coordinate GI.FiniteAlgebra.Transport
open Mixed.EvaluationRAM

namespace Point

variable {d : ℕ} (z : Point d) [Nontrivial z.M.V] (r : Fin z.C.lineRows.length)


abbrev lineReply :=
  let x := z.evalCell r
  x.D.evaluationLinesOfGamma x.e x.positive (z.factorial r) (z.outer_gamma r) x.source x.target

def restoreTask : Restore.Task :=
  letI := z.C.fieldEquality
  Restore.task z.view (z.C.rawAction r) (z.evalCell r).D.basis z.C.scalarBasis z.y
    (z.lineReply r)

end Point

end GI.RAM.First.Quartic.Inflation.Affine.Terminal

