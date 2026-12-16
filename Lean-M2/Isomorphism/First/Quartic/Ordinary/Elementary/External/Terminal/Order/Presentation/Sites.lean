import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Presentation.Layout
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Presentation.Map

/-!
# The active-slot order is the position order of the formal product
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.Presentation

open Formula Image GI.RAM.Quartic.Spectral GI.Faithful
open GI.Vector.Coordinates GI.Vector.Affine.Frame.Coordinate
open Mixed.EvaluationRAM Mixed.EvaluationRAM.Header

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {e : β → α}
    {d : α → ℕ} {z : ∀ i, Point (d i)} [∀ i, Nontrivial (z i).M.V]
    {r : ∀ i, Fin (z i).C.lineRows.length}

abbrev Active (Γ : Formula.Context α) {d : α → ℕ} (z : ∀ i, Point (d i))
    (a : ∀ i, (z i).C.activeSlots) :=
  At Γ (fun i => (z i).C.activeRows) a

abbrev cells (z : ∀ i, Point (d i)) [∀ i, Nontrivial (z i).M.V]
    (r : ∀ i, Fin (z i).C.lineRows.length) := fun i => (z i).evalCell (r i)

abbrev Rows (Γ : Formula.Context α) (z : ∀ i, Point (d i)) [∀ i, Nontrivial (z i).M.V]
    (r : ∀ i, Fin (z i).C.lineRows.length) (a : ∀ i, ((z i).evalCell (r i)).X) :=
  Site Γ (cells z r) a

theorem toRows (r : ∀ i, Fin (z i).C.lineRows.length)
    {a : ∀ i, (z i).C.activeSlots} (ha : Active Γ z a) :
    Rows Γ z r (fun i => rows (z i) (r i) (a i)) :=
  bindEq (mapped (fun i => rows (z i) (r i)) ha)
    (fun i => (positions (z i) (r i)).symm) (fun _ => rfl)

theorem fromRows {a : ∀ i, ((z i).evalCell (r i)).X} (ha : Rows Γ z r a) :
    Active Γ z (fun i => (rows (z i) (r i)).symm (a i)) :=
  recover (l := fun i => (z i).C.activeRows) (b := a)
    (fun i => rows (z i) (r i)) (fun i => (rows (z i) (r i)).symm)
    (fun i => (rows (z i) (r i)).symm_apply_apply)
    (bindEq ha (fun i => positions (z i) (r i)) (fun _ => rfl))

theorem byRows (a : ∀ i, ((z i).evalCell (r i)).X) (ha : Rows Γ z r a) :
    ∃ s : ∀ i, (z i).C.activeSlots, Active Γ z s ∧
      (fun i => rows (z i) (r i) (s i)) = a :=
  ⟨_,fromRows (z := z) (r := r) ha,funext fun i => (rows (z i) (r i)).apply_symm_apply (a i)⟩

theorem colorTest (h : Shown Γ z) (hr : Num Γ (fun i => (r i).val))
    (a b : ∀ i, ((z i).evalCell (r i)).X) (ha : Rows Γ z r a) (hb : Rows Γ z r b) :
    Num Γ (fun i => bit (((z i).evalCell (r i)).Y.color (a i) =
      ((z i).evalCell (r i)).Y.color (b i))) := by
  obtain ⟨s,hs,rfl⟩ := byRows a ha
  obtain ⟨t,ht,rfl⟩ := byRows b hb
  have u := (h.activeScan r hr s hs).1
  have v := (h.activeScan r hr t ht).1
  exact (OrbitScan.same (fun i => (z i).C.activeRows_spec) u v).congr fun i =>
    congrArg bit (propext (sameColor (z i) (r i) (s i) (t i)).symm)

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.Presentation
