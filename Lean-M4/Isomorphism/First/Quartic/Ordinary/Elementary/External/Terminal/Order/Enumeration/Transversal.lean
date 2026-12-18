import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Stream
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Task

/-!
# Reassembling line answers on the original row group
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Position.Batches GI.FiniteAlgebra.Dispatch

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace Point

variable {d : ℕ} (z : Point d) [Nontrivial z.M.V] (r : z.Row)

abbrev tails := (z.atom r).display.branches (z.atom r).gens

abbrev lifted (g : (z.atom r).group) :=
  Result.shift (z.atom r).display.K.subtype g (z.branch r g).answer

theorem merged : (z.restoreTask r).reply = GeneratorCoset.merge ((z.tails r).map (z.lifted r)) :=
  (z.atom r).display.merged z.C.scalarBasis z.hd (z.atom r).display_respects
    ((z.atom r).action.π z.y.source) ((z.atom r).action.π z.y.target)
    (z.atom r).gens (z.atom r).generated

end Point

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
