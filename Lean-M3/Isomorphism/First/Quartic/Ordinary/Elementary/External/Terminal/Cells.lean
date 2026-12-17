import GIReduce.Bound.Enumeration.Ordinary.Cells
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Moves

/-!
# Restoring the target shift after a single stabilizer call
-/

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Coordinate


open GI.FiniteAlgebra.Dispatch

namespace Point

variable {d : ℕ} (z : Point d) (i j : z.Label)

theorem no_cell (h : z.mover i j = none) : z.grid.cell i j = none := by
  change (z.chart.solve z.y i j z.table.localSolve).reply.data = _
  unfold Chart.solve
  split
  · rfl
  · rename_i g hg
    exact False.elim (Option.some_ne_none g (hg.symm.trans h))

theorem cell {g : z.M.G} (h : z.mover i j = some g) :
    z.grid.cell i j = Result.shift (z.act.stabilizer i).subtype g ((z.back g).fixed i) := by
  change (z.chart.solve z.y i j z.table.localSolve).reply.data = _
  unfold Chart.solve
  split
  · rename_i he
    exact False.elim (Option.some_ne_none g (h.symm.trans he))
  · rename_i k hk
    obtain rfl := Option.some.inj (hk.symm.trans h)
    rfl

end Point

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}

variable (w : Shown Γ z) (l : Labels Γ z) (i j : ∀ b, (z b).Label)
    (hi : Num Γ (fun b => (i b).val)) (hj : Num Γ (fun b => (j b).val))

include w l hi hj

variable (fixed : FixedVisible)
include fixed

theorem shifted (g : ∀ b, (z b).M.G) (h : ∀ b, (z b).mover (i b) (j b) = some (g b)) :
    Word Γ (fun b => Solvable.reply (z b).u ((z b).grid.cell (i b) (j b))) := by
  have hg := mover w l i j hi hj g h
  let t := fun b => (z b).back (g b)
  have raw := fixed t (w.back g hg) (l.back g) i hi
  apply (Solvable.shift (fun b => (z b).u) (fun b => ((z b).act.stabilizer (i b)).subtype)
    g (fun b => (t b).fixed (i b)) w.data.degree hg raw).congr
  intro b
  rw [(z b).cell _ _ (h b)]

theorem entry :
    Word Γ (fun b => Solvable.reply (z b).u ((z b).grid.cell (i b) (j b))) := by
  refine cases_word (noMover w l i j hi hj) ?_ ?_
  · apply (Word.bit _ false).congr
    intro b
    rw [(z b.val).no_cell _ _ b.property]
    rfl
  let β := {b // ¬ (z b).mover (i b) (j b) = none}
  let e : β → α := Subtype.val
  let g := fun b : β => ((z (e b)).mover (i (e b)) (j (e b))).get
    (Option.isSome_iff_ne_none.mpr b.property)
  exact shifted (w.reindex e) (l.reindex e) (fun b => i (e b)) (fun b => j (e b))
    (hi.reindex e) (hj.reindex e) fixed g (fun _ => (Option.some_get _).symm)

omit w l hi hj in
theorem render (labels : LabelsVisible) : Renders := by
  intro α Γ d z w
  have h := labels z w
  exact ⟨h.count,h.gens,fun _ e a he i j hi hj =>
    entry (w.pull e a he) (h.pull e a he) i j hi hj fixed⟩

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
