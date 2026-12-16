import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Visit.Run
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Units.Solver
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Budget.Run
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Local.Solve

/-!
# A uniform solution of the local test given the intersection phase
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

theorem answer_of_joined (join : Joined) (h : Prime.Visible Γ x)
    (r : Rates Γ x) (hf : ∀ i, Span.Faithful (x i)) (hg : ∀ i, Mail.Genuine (x i)) :
    Word Γ (fun i => Pullback.reply (x i).act
      ((x i).N.localSolve (x i).B.e (x i).B.positive (h.display.good i).1
        (h.display.good i).2).answer) := by
  have good (i : α) : Valid (x i) := ⟨hf i,hg i,h.display.good i,h.ordered i⟩
  exact Local.localSolve (mail := Address.mail) (r := fun i => (x i).a)
    h.display.good (handles UnitRAM.serves budget join r good)
    ((Mail.packet_of_visible h).congr fun i => (Address.code (x i)).symm) h.total
    r.requests (fun _ => le_rfl) (capacity h) (fun i => small (good i))

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

