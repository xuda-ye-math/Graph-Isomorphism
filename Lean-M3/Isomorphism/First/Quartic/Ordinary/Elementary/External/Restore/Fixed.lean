import GIReduce.Bound.Enumeration.Ordinary.Cells
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Restore.Reorder
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Separation

/-!
# From fixed-coordinate line answers to the exact local table words
-/

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Coordinate


/-- Apply the same field solve before or after a permutation of the chart.
The equality identifies the exact shifted and compressed word, so that a
coarser equality of solution sets cannot instantiate the rule. -/
theorem fixed_word {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}
    (i : ∀ b, (z b).Label) (t : α → Restore.Task) (w : ∀ b, (t b).Reading)
    {D s : α → ℕ} (R : ∀ b, Numbered (D b) (s b) (t b).H)
    (eq : ∀ b, Solvable.reply (t b).act (Tables.shrink (R b) (t b).answer) =
      Solvable.reply ((z b).restricted (i b)) ((z b).fixed (i b)))
    (visible : Restore.Visible Γ t w)
    (lines : Word Γ (fun b => Solvable.reply (t b).act (t b).reply)) :
    Word Γ (fun b => Solvable.reply ((z b).restricted (i b)) ((z b).fixed (i b))) :=
  (visible.shortened R lines).congr eq

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
