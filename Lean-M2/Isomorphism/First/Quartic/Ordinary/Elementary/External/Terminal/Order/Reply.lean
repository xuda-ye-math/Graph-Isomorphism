import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Task
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Evaluation.Solve

/-!
# Computing the unshortened line answer in the original domain
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.Primitive
open GI.Vector.Affine.Frame.Coordinate GI.FiniteAlgebra.Transport
open Mixed.EvaluationRAM

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}
    [∀ i, Nontrivial (z i).M.V] (w : Shown Γ z) (r : ∀ i, Fin (z i).C.lineRows.length)


include w in
theorem Shown.lineWord (hr : Num Γ (fun i => (r i).val))
    (h : Feed Γ (fun i => (z i).evalCell (r i))) (s : Roster Γ (fun i => (z i).evalCell (r i))) :
    Word Γ (fun i => Solvable.reply ((z i).restoreTask (r i)).act
      ((z i).restoreTask (r i)).reply) :=
  Mixed.EvaluationRAM.solve (x := fun i => (z i).evalCell (r i))
    (fun i => (z i).u) (fun i => (z i).view) w.data.degree h s (w.prices r s) (w.actualGens r hr)

end GI.RAM.First.Quartic.Inflation.Affine.Terminal

