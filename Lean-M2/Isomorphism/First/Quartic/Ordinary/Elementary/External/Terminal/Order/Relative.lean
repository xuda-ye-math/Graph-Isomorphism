import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Task
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Restore.Reorder

/-!
# The exact ordered answer after relative scalar recovery
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.Primitive
open GI.Vector.Affine.Frame.Coordinate GI.FiniteAlgebra.Transport
open Mixed.EvaluationRAM

namespace Point

variable {d : ℕ} (z : Point d) [Nontrivial z.M.V] (r : Fin z.C.lineRows.length)


abbrev rowNumber := Restore.numbered z.C.rawChart (z.C.indexedOrder r)

abbrev rawLocal :=
  letI := z.C.fieldEquality
  z.C.rawChart.relativeDispatch z.y (z.C.indexedOrder r)
    ((z.C.rawAction r).recover (z.evalCell r).D.basis z.C.scalarBasis z.y (z.lineReply r))

theorem relative :
    Solvable.reply (z.restoreTask r).act
      (Tables.shrink (z.rowNumber r) (z.restoreTask r).answer) =
    Solvable.reply (z.u.comp (z.C.rawStabilizer r).subtype) (z.rawLocal r).reply := by
  let := z.C.fieldEquality
  exact Restore.relative z.view (z.C.rawAction r) (z.evalCell r).D.basis z.C.scalarBasis
    z.y (z.lineReply r)

abbrev display := (z.C.displayedTable z.hd z.main
  (z.C.basedData z.C.activeRows z.C.activeRows_spec)).val

abbrev selected := z.display.plan.localSolve z.y (z.C.indexedOrder r)

theorem raw_eq : (z.rawLocal r).reply = (z.selected r).reply := rfl

theorem reindexed :
    Solvable.reply (z.u.comp (z.C.rawStabilizer r).subtype) (z.rawLocal r).reply =
    Solvable.reply (z.restricted r) (z.fixed r) :=
  (congrArg (Solvable.reply (z.u.comp (z.C.rawStabilizer r).subtype)) (z.raw_eq r)).trans
    (Restore.reordered z.u z.display.plan.chart z.C.indexedOrder z.y r (z.selected r))

theorem precise :
    Solvable.reply (z.restoreTask r).act
      (Tables.shrink (z.rowNumber r) (z.restoreTask r).answer) =
    Solvable.reply (z.restricted r) (z.fixed r) :=
  (z.relative r).trans (z.reindexed r)

end Point

end GI.RAM.First.Quartic.Inflation.Affine.Terminal

