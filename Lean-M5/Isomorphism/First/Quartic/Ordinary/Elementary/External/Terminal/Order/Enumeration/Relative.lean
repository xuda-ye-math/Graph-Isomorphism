import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Task
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Separation
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Restore.Reorder

/-!
# Scalar recovery followed by reordering

Compression uses the original relative presentation. Reordering then
preserves the entire reply, including the order of all generators.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace Point

variable {d : ℕ} (z : Point d) [Nontrivial z.M.V] (r : z.Row)

abbrev rowNumber := Restore.numbered (z.C.jointChart z.main) (z.C.jointOrder z.main r)

abbrev selected := (z.atom r).entry z.hd z.y

theorem relative :
    Solvable.reply (z.restoreTask r).act
      (Tables.shrink (z.rowNumber r) (z.restoreTask r).answer) =
    Solvable.reply (z.rowAct r) (z.selected r).reply := by
  let := z.C.fieldEquality
  exact Restore.relative z.view (z.atom r).action (z.atom r).columns.quotientBasis
    z.C.scalarBasis z.y (z.lineReply r)

theorem reindexed :
    Solvable.reply (z.rowAct r) (z.selected r).reply =
    Solvable.reply (z.restricted r) (z.fixed r) :=
  Restore.reordered z.u (z.C.jointChart z.main) (z.C.jointOrder z.main) z.y r (z.selected r)

theorem precise :
    Solvable.reply (z.restoreTask r).act
      (Tables.shrink (z.rowNumber r) (z.restoreTask r).answer) =
    Solvable.reply (z.restricted r) (z.fixed r) :=
  (z.relative r).trans (z.reindexed r)

end Point
end GI.RAM.First.Quartic.Inflation.Affine.Terminal
