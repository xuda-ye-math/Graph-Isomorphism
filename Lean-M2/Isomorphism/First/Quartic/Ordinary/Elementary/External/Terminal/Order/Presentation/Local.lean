import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Presentation.Sites
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Moving.Representatives

/-!
# Transporting displayed local values through the product embeddings
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.Presentation

open Formula Image GI.RAM.Quartic.Spectral GI.Faithful
open GI.Vector.Coordinates GI.Vector.Affine.Frame.Coordinate
open Mixed.EvaluationRAM Mixed.EvaluationRAM.Header

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {e : β → α}
    {d : α → ℕ} {z : ∀ i, Point (d i)} [∀ i, Nontrivial (z i).M.V]
    {r : ∀ i, Fin (z i).C.lineRows.length}

abbrev Local (Γ : Formula.Context α) (z : ∀ i, Point (d i)) [∀ i, Nontrivial (z i).M.V]
    (r : ∀ i, Fin (z i).C.lineRows.length) (a : ∀ i, (z i).C.activeSlots)
    (g : ∀ i, ((z i).evalCell (r i)).G) :=
  Header.Entry Γ (cells z r) (fun i => rows (z i) (r i) (a i)) g

variable (a : ∀ i, (z i).C.activeSlots)

theorem localLength (h : Shown Γ z) (hr : Num Γ (fun i => (r i).val))
    (ha : Active Γ z a) :
    Num Γ (fun i => (((z i).evalCell (r i)).D.localList (rows (z i) (r i) (a i))).length) := by
  have ht := (h.activeScan r hr a ha).1
  apply (h.activeRosterLength _ ht).congr
  intro i
  have eq := congrArg List.length (localValues (z i) (r i) (a i))
  rw [Header.values,List.length_map,List.length_map] at eq
  exact eq.symm

theorem localOf {t : ∀ i, types (z i) (r i) (kind (z i) (r i) (a i))}
    (h : At Γ (fun i => lists (z i) (r i) (kind (z i) (r i) (a i))) t) :
    Local Γ z r a (fun i => insert (z i) (r i) (kind (z i) (r i) (a i)) (t i)) :=
  bindEq (mapped (fun i => insert (z i) (r i) (kind (z i) (r i) (a i))) h)
    (fun i => (localValues (z i) (r i) (a i)).symm) (fun _ => rfl)

theorem splitLocal {g : ∀ i, ((z i).evalCell (r i)).G} (h : Local Γ z r a g) :
    ∃ t : ∀ i, types (z i) (r i) (kind (z i) (r i) (a i)),
      At Γ (fun i => lists (z i) (r i) (kind (z i) (r i) (a i))) t ∧
      (fun i => insert (z i) (r i) (kind (z i) (r i) (a i)) (t i)) = g := by
  obtain ⟨t,ht,e⟩ := unmap
    (l := fun i => lists (z i) (r i) (kind (z i) (r i) (a i))) (b := g)
    (fun i => insert (z i) (r i) (kind (z i) (r i) (a i)))
    (bindEq h (fun i => localValues (z i) (r i) (a i)) (fun _ => rfl))
  exact ⟨t,ht,funext e⟩

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.Presentation
