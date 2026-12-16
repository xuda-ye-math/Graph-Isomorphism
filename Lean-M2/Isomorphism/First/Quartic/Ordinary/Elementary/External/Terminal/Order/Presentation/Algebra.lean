import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Presentation.Local
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Moving.Operations

/-!
# The local multiplication and color tests of a raw evaluation cell
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.Presentation

open Formula Image GI.RAM.Quartic.Spectral GI.Faithful
open GI.Vector.Coordinates GI.Vector.Affine.Frame.Coordinate
open Mixed.EvaluationRAM Mixed.EvaluationRAM.Header

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {e : β → α}
    {d : α → ℕ} {z : ∀ i, Point (d i)} [∀ i, Nontrivial (z i).M.V]
    {r : ∀ i, Fin (z i).C.lineRows.length}

variable (h : Shown Γ z) (hr : Num Γ (fun i => (r i).val))
include h hr

theorem identityEntry (a : ∀ i, (z i).C.activeSlots) (ha : Active Γ z a) :
    Local Γ z r a (fun _ => 1) := by
  have hq := (h.activeScan r hr a ha).1
  have unit := h.activeOne _ hq
  exact At.congr (localOf (z := z) (r := r) a (t := fun _ => 1) unit) fun _ => map_one _

theorem productEntry (a : ∀ i, (z i).C.activeSlots) (ha : Active Γ z a)
    (g k : ∀ i, ((z i).evalCell (r i)).G)
    (hg : Local Γ z r a g) (hk : Local Γ z r a k) :
    Local Γ z r a (fun i => g i * k i) := by
  obtain ⟨s,hs,rfl⟩ := splitLocal a hg
  obtain ⟨t,ht,rfl⟩ := splitLocal a hk
  have hq := (h.activeScan r hr a ha).1
  have prod := h.activeMul _ hq s t hs ht
  exact At.congr (localOf (z := z) (r := r) a (t := fun i => s i * t i) prod)
    fun i => map_mul _ (s i) (t i)

theorem access : Access Γ (cells z r) where
  count := h.layers.activeLength.congr fun i => by
    change _ = ((z i).evalCell (r i)).D.positions.length
    rw [positions,List.length_map]
  copies i := copies (z i) (r i)
  same {_} {_} {e} inc := colorTest (h.pull e inc.port inc.value) (r := fun i => r (e i)) (hr.weaken inc)
  length := by
    intro β Δ e inc a ha
    obtain ⟨s,hs,rfl⟩ := byRows (z := fun i => z (e i)) (r := fun i => r (e i)) a ha
    exact localLength (z := fun i => z (e i)) (r := fun i => r (e i)) s
      (h.pull e inc.port inc.value) (hr.weaken inc) hs
  unit := by
    intro β Δ e inc a ha
    obtain ⟨s,hs,rfl⟩ := byRows (z := fun i => z (e i)) (r := fun i => r (e i)) a ha
    exact identityEntry (r := fun i => r (e i)) (h.pull e inc.port inc.value) (hr.weaken inc) s hs
  multiply := by
    intro β Δ e inc a ha g k hg hk
    obtain ⟨s,hs,rfl⟩ := byRows (z := fun i => z (e i)) (r := fun i => r (e i)) a ha
    exact productEntry (r := fun i => r (e i)) (h.pull e inc.port inc.value) (hr.weaken inc)
      s hs g k hg hk

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.Presentation
