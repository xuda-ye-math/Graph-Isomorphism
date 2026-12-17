import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Point
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Restore.Call

/-!
# The uncorrected line answer at a mixed chart coordinate
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace Point

variable {d : ℕ} (z : Point d) [Nontrivial z.M.V] (r : z.Row)

abbrev lineReply :=
  (z.atom r).display.enumerationLines z.C.scalarBasis z.hd (z.atom r).display_respects
    ((z.atom r).action.π z.y.source) ((z.atom r).action.π z.y.target)
    (z.atom r).gens (z.atom r).generated

def restoreTask : Restore.Task :=
  letI := z.C.fieldEquality
  Restore.task z.view (z.atom r).action (z.atom r).columns.quotientBasis z.C.scalarBasis
    z.y (z.lineReply r)

end Point
end GI.RAM.First.Quartic.Inflation.Affine.Terminal
