import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Pass
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Relative
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Observation

/-!
# The complete answer at a fixed mixed label

Actual orbit readings determine the scalar correction after the
projective answer has been merged. The same compression is then read
on the reordered chart.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}
    [∀ i, Nontrivial (z i).M.V] (w : Shown Γ z)
    (r : ∀ i, (z i).Row) (hr : Num Γ (fun i => (r i).val))

-- No row traversal here inspects the recognition search.
attribute [local irreducible] Frame.Chief.letterCount

include w hr in
theorem Shown.fixedWord (branch : BranchVisible)
    (hs : PermList Γ (fun i => ((z i).tails (r i)).map ((z i).rowAct (r i))))
    {a : ∀ i, ((z i).restoreTask (r i)).Reading}
    (v : Restore.Visible Γ (fun i => (z i).restoreTask (r i)) a) :
    Word Γ (fun i => Solvable.reply ((z i).restricted (r i)) ((z i).fixed (r i))) :=
  (v.shortened (fun i => (z i).rowNumber (r i)) (w.lineWord r hr branch hs)).congr
    (fun i => (z i).precise (r i))

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
