import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Presentation.Raw
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Presentation.Local
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Moving.Read

/-!
# Computing stabilizer transitions in the original permutation numbering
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

theorem count : Num Γ (fun i => ((z i).evalCell (r i)).D.gens.length) := by
  have n := Atom.Probe.count (l := fun i => (z i).C.rawGens (r i)) (f := fun i g => (z i).u g.val)
    (h.rawGens r hr)
  exact n.congr fun i => (congrArg List.length (originals (z i) (r i))).symm.trans (List.length_map _)

theorem element (g : ∀ i, Member (z i) (r i))
    (hg : At Γ (fun i => ((z i).evalCell (r i)).D.gens) g) :
    Scan.Table Γ (fun i => (z i).u (forget (z i) (r i) (g i)).val) := by
  have k := mapped (fun i => forget (z i) (r i)) hg
  have idx : At Γ (fun i => (z i).C.rawGens (r i)) (fun i => forget (z i) (r i) (g i)) :=
    bindEq k (fun i => originals (z i) (r i)) (fun _ => rfl)
  exact At.readPerm idx (fun i g => (z i).u g.val) h.data.degree (h.rawGens r hr)

variable (g : ∀ i, Raw (z i) (r i)) (hg : Scan.Table Γ (fun i => (z i).u (g i).val))
    (a : ∀ i, (z i).C.activeSlots) (ha : Active Γ z a)
include hg ha

omit hr in
theorem priorAt : Active Γ z (fun i => prior (z i) (r i) (g i) (a i)) := by
  have inv : Scan.Table Γ (fun i => (z i).u ((g i).val⁻¹)) := by
    apply Word.congr (hg.inv h.data.degree)
    intro i
    simp only [map_inv]
  have k := h.layers.activePerm a ha (fun i => (g i).val⁻¹) inv
  exact At.congr k fun i => by simp only [prior,map_inv]

theorem loopTable :
    Scan.Table Γ (fun i => (z i).u (loop (z i) (r i) (g i) (a i)).val) := by
  have u := (h.activeScan r hr a ha).2
  have moved := h.layers.activePerm a ha (fun i => (g i).val) hg
  have v := (h.activeScan r hr _ moved).2
  apply Word.congr ((v.mul hg h.data.degree).mul (u.inv h.data.degree) h.data.degree)
  intro i
  simp only [loop_eq,map_mul,map_inv]

theorem loopEntry :
    Local Γ z r a (fun i => term (z i) (r i) (g i) (a i)) := by
  have u := (h.activeScan r hr a ha).1
  have w := h.activeRead _ u (fun i => loop (z i) (r i) (g i) (a i)) (loopTable h hr g hg a ha)
  exact localOf (r := r) a
    (t := fun i => (factor (z i) (r i) (kind (z i) (r i) (a i))).read
      (loop (z i) (r i) (g i) (a i))) w

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.Presentation
