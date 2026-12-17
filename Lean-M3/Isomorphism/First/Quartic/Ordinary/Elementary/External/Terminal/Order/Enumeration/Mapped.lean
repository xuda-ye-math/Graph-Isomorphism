import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Base
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Color
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Indexed

/-!
# Reading the motion of an original subgroup element in the evaluation cell
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra GI.Primitive
open GI.Faithful.Ordinary.Elementary.Completion.Ticket
open Mixed.EvaluationRAM GI.RAM.ShortRead

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

attribute [local irreducible] Frame.Chief.letterCount

open Mixed.EvaluationRAM.Header Mixed LabelScheme


namespace Point

variable {d : ℕ} (z : Point d) [Nontrivial z.M.V]
    (r : z.Row) (g : (z.atom r).group) (u : (z.atom r).subgroup)

def mappedWord : (z.atom r).table.AmbientAt := (z.evalCell r g).D.map u

theorem mapped_outer : (z.mappedWord r g u).val.outer = (z.atom r).outer u := rfl

theorem mapped_multipliers :
    (z.mappedWord r g u).val.base = Sum.elim
      (fun b => (z.atom r).multiplier u ((z.atom r).previousSlot u b)) (fun _ => 1) := rfl

theorem mapped_base (a : (z.atom r).Address) :
    (z.mappedWord r g u).val.base a = (z.atom r).baseValue u a := by
  rw [z.mapped_multipliers]
  cases a <;> rfl

end Point

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
