import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Presentation.Orbit
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Presentation.Algebra
import Isomorphism.First.Quartic.First.Linear.Jobs.Independent.Route

/-!
# Extracting the active route from a displayed formal motion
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
    (w : ∀ i, Ambient (z i) (r i))
    (m : Motion Γ (cells z r) (fun i => formal (z i) (r i) (w i)))
    (a : ∀ i, (z i).C.activeSlots) (ha : Active Γ z a)

include m ha

theorem routeSource :
    Active Γ z (fun i => sourceRow (z i) (r i) (w i) (a i)) := by
  have out := m.outer (here Γ) _ (toRows r ha)
  have e : Rows Γ z r (fun i => rows (z i) (r i) (sourceRow (z i) (r i) (w i) (a i))) :=
    At.congr out fun i => row_eq (z i) (r i) (w i) (a i)
  exact At.congr (fromRows (z := z) (r := r) e) fun i => (rows (z i) (r i)).symm_apply_apply _

include h hr

theorem routeValue :
    At Γ (fun i => lists (z i) (r i) (kind (z i) (r i) (a i)))
      (fun i => value (z i) (r i) (w i) (a i)) := by
  have hq := routeSource (r := r) w m a ha
  have v := m.base (here Γ) _ (toRows r hq)
  have k : Local Γ z r a (fun i => multiplier (z i) (r i) (w i) (a i)) :=
    (access h hr).transfer
      (a := fun i => rows (z i) (r i) (sourceRow (z i) (r i) (w i) (a i)))
      (b := fun i => rows (z i) (r i) (a i))
      (fun i => row_color (z i) (r i) (w i) (a i)) v
  obtain ⟨t,ht,eq⟩ := splitLocal a k
  apply At.congr ht
  intro i
  exact (component_insert (z i) (r i) (kind (z i) (r i) (a i)) (t i)).symm.trans
    (congrArg (component (z i) (r i) (kind (z i) (r i) (a i))) (congrFun eq i))

theorem routeLetter :
    Scan.Table Γ (fun i => (z i).u ((path (z i) (r i) (w i)).letter (a i))) := by
  have src := routeSource (r := r) w m a ha
  have ht := (h.activeScan r hr _ src).2
  obtain ⟨index,endTable⟩ := h.activeScan r hr a ha
  have rep := h.activeRepresentative _ index
    (fun i => value (z i) (r i) (w i) (a i)) (routeValue h hr w m a ha)
  apply Word.congr (((ht.inv h.data.degree).mul rep h.data.degree).mul endTable h.data.degree)
  intro i
  simp only [letter_eq,map_mul,map_inv]

omit ha in
theorem route : RouteData Γ z (fun i => path (z i) (r i) (w i)) := by
  intro β Δ e inc a ha
  have step := m.weaken inc
  exact ⟨routeSource (r := fun i => r (e i)) (fun i => w (e i)) step a ha,
    routeLetter (r := fun i => r (e i)) (h.pull e inc.port inc.value) (hr.weaken inc)
      (fun i => w (e i)) step a ha⟩

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.Presentation
