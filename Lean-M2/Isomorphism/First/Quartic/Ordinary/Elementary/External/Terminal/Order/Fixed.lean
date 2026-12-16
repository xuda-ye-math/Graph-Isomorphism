import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Relative
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Reply
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Restore.Fixed

/-!
# Computing the fixed-label answer after scalar recovery
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.Primitive
open GI.Vector.Affine.Frame.Coordinate GI.FiniteAlgebra.Transport
open Mixed.EvaluationRAM

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}
    [∀ i, Nontrivial (z i).M.V] (w : Shown Γ z) (r : ∀ i, Fin (z i).C.lineRows.length)


include w in
theorem Shown.fixedWord (hr : Num Γ (fun i => (r i).val))
    (h : Feed Γ (fun i => (z i).evalCell (r i))) (s : Roster Γ (fun i => (z i).evalCell (r i)))
    (a : ∀ i, ((z i).restoreTask (r i)).Reading)
    (v : Restore.Visible Γ (fun i => (z i).restoreTask (r i)) a) :
    Word Γ (fun i => Solvable.reply ((z i).restricted (r i)) ((z i).fixed (r i))) :=
  fixed_word (z := z) r (fun i => (z i).restoreTask (r i)) a
    (fun i => (z i).rowNumber (r i)) (fun i => (z i).precise (r i)) v (w.lineWord r hr h s)

end GI.RAM.First.Quartic.Inflation.Affine.Terminal

