import GITheory.Bound.Enumeration.Scale
import Isomorphism.First.Quartic.Ordinary.RowMarks.Access
import Isomorphism.First.Quartic.Ordinary.RowMarks.AlphabetSize
import Isomorphism.First.Quartic.Ordinary.RowMarks.Letters
import GITheory.Bound.Quartic.Scale

/-!
# Reading all natural and regular alphabet lengths

The frame's embedding bound caps every simple target by the same
degree-dependent work scale. Slot and projection indices come from
the active-position columns. No group order is supplied as advice.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary

variable {α : Type} {Γ : Formula.Context α} {x : α → Layers.Input}
    (h : Layers.Given Γ x) (hp : ∀ i, FrameTable.Pointwise (x i).F)
    (o : First.Quartic.Inflation.Affine.Height.Operations)
    (hw : Num Γ (fun i => GI.Enumeration.workScale (x i).d))

theorem atom_bound {d : ℕ} {j : Internal d} (F : Frame j) (a : F.Axis) :
    Nat.card (F.Atom a) ≤ GI.Enumeration.workScale d :=
  (F.atom_embeds a).card.trans (GI.Enumeration.factorial_le_work d)

include h hp o hw

theorem alphabet (a : ∀ i, (x i).F.Axis)
    (hk : Num Γ (fun i => (a i).1.val)) (ht : Num Γ (fun i => (a i).2.val)) :
    Num Γ (fun i => ((x i).F.alphabet (a i)).points.length) := by
  obtain ⟨hn,hl⟩ := target_data h hp o a hk ht
  let v := fun i => model (x i).F (a i)
  let : ∀ i, IsSimpleGroup (v i).G := fun i =>
    inferInstanceAs (IsSimpleGroup ((x i).F.Atom (a i)))
  let : ∀ i, Group.IsPerfect (v i).G := fun i =>
    inferInstanceAs (Group.IsPerfect ((x i).F.Atom (a i)))
  exact size_num v (fun i => (x i).F.atomGens (a i)) (fun i => (x i).F.atom_generated (a i))
    (fun i => (x i).F.alphabet (a i)) hn hl hw (fun i => atom_bound (x i).F (a i))

theorem sizes (b : Bool) : Sizes Γ (fun i => (x i).F) b := by
  let n := fun i => (x i).F.positionCount b
  have h' := lift_given h n
  have hp' := fun z : Σ i, Fin (n i) => hp z.1
  have e := axes h' hp' o b
  have k := Num.finIndex Γ n
  exact ⟨count h hp o b,
    alphabet h' hp' o (hw.liftFin n)
      (fun z => (((x z.1).F.positionNumber b).symm z.2).val)
      (e.slot Sigma.snd k) (e.part Sigma.snd k)⟩

end GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
