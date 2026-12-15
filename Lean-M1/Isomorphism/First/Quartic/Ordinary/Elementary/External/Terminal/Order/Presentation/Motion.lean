import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Presentation.Loops
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Presentation.Algebra

/-!
# The restricted stabilizer motion in the full mixed model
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

omit hr in
theorem output (g : ∀ i, Member (z i) (r i))
    (hg : Scan.Table Γ (fun i => (z i).u (forget (z i) (r i) (g i)).val))
    (a : ∀ i, ((z i).evalCell (r i)).X) (ha : Rows Γ z r a) :
    Rows Γ z r (fun i => (((z i).evalCell (r i)).D.map (g i)).val.outer (a i)) := by
  obtain ⟨s,hs,rfl⟩ := byRows a ha
  have top := h.layers.activePerm s hs (fun i => (forget (z i) (r i) (g i)).val) hg
  exact At.congr (toRows r top) fun i => (outer (z i) (r i) (g i) (s i)).symm

theorem places (g : ∀ i, Member (z i) (r i))
    (hg : Scan.Table Γ (fun i => (z i).u (forget (z i) (r i) (g i)).val))
    (a : ∀ i, ((z i).evalCell (r i)).X) (ha : Rows Γ z r a) :
    Header.Entry Γ (cells z r) a
      (fun i => (((z i).evalCell (r i)).D.map (g i)).val.base (a i)) := by
  obtain ⟨s,hs,rfl⟩ := byRows a ha
  let k := fun i => forget (z i) (r i) (g i)
  let t := fun i => prior (z i) (r i) (k i) (s i)
  have ht := priorAt (r := r) h k hg s hs
  have v := loopEntry h hr k hg t ht
  have trans := (access h hr).transfer
    (a := fun i => rows (z i) (r i) (t i)) (b := fun i => rows (z i) (r i) (s i))
    (fun i => priorColor (z i) (r i) (k i) (s i)) v
  exact At.congr trans fun i => (base (z i) (r i) (g i) (s i)).symm

theorem motion (g : ∀ i, Member (z i) (r i))
    (hg : At Γ (fun i => ((z i).evalCell (r i)).D.gens) g) :
    Motion Γ (cells z r) (fun i => ((z i).evalCell (r i)).D.map (g i)) where
  outer {_} {_} {e} inc := output (r := fun i => r (e i))
    (h.pull e inc.port inc.value) (fun i => g (e i)) ((element h hr g hg).weaken inc)
  base {_} {_} {e} inc := places (r := fun i => r (e i))
    (h.pull e inc.port inc.value) (hr.weaken inc) (fun i => g (e i)) ((element h hr g hg).weaken inc)

theorem source : Header.Source Γ (cells z r) where
  toAccess := access h hr
  generators i := generators (z i) (r i)
  plain i := plain (z i) (r i)
  number := count h hr
  move {_} {_} {e} inc := motion (r := fun i => r (e i))
    (h.pull e inc.port inc.value) (hr.weaken inc)

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.Presentation
