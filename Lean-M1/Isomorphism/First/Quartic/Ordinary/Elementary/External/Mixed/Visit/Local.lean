import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Visit.Answer
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Join.Run

/-!
# The complete physical mixed transporter for prime evaluation nodes
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open GI.RAM.Quartic GI.FiniteAlgebra Module MulOpposite

open ShortRead
open Local

variable {α : Type} {Γ : Formula.Context α} {x : α → Prime.Job}

theorem answer (h : Prime.Visible Γ x) (r : Rates Γ x)
    (hf : ∀ i, Span.Faithful (x i)) (hg : ∀ i, Mail.Genuine (x i)) :
    Word Γ (fun i => Pullback.reply (x i).act
      ((x i).N.localSolve (x i).B.e (x i).B.positive (h.display.good i).1
        (h.display.good i).2).answer) := by
  have all : Joined := by
    intro β Δ u
    exact Join.ordinary (u := u) UnitRAM.serves budget
  exact answer_of_joined all h r hf hg

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

