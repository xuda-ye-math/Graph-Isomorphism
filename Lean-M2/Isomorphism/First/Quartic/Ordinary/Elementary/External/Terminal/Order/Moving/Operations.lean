import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Moving.Read

/-!
# Group operations in the local roster numbering

Use representatives in the ambient permutation representation,
then look up the image of the product or inverse. Reading the
identity directly handles the case of a one-element image.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.Vector.Coordinates

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}
    (w : Shown Γ z) [∀ i, Nontrivial (z i).M.V]

include w

variable (a : ∀ i, (z i).C.activeSlots)
    (ha : Spectral.At Γ (fun i => (z i).C.activeRows) a)

include ha

theorem Shown.activeOne :
    Spectral.At Γ (fun i => ((z i).C.localFactor (z i).main (a i)).roster) (fun _ => 1) := by
  have ht : Scan.Table Γ (fun i => (z i).u (1 : (z i).M.G)) := by
    apply Word.congr (Scan.Table.identity w.data.degree)
    intro i
    simp only [map_one]
  exact (w.activeRead a ha (fun _ => 1) ht).congr fun _ => map_one _

theorem Shown.activeInv
    (m : ∀ i, ((z i).C.localFactor (z i).main (a i)).H)
    (hm : Spectral.At Γ (fun i => ((z i).C.localFactor (z i).main (a i)).roster) m) :
    Spectral.At Γ (fun i => ((z i).C.localFactor (z i).main (a i)).roster)
      (fun i => (m i)⁻¹) := by
  let g := fun i => (z i).C.activeRepresentative (z i).main (a i) (m i)
  have ht : Scan.Table Γ (fun i => (z i).u (g i).val⁻¹) := by
    apply Word.congr ((w.activeRepresentative a ha m hm).inv w.data.degree)
    intro i
    simp only [g,map_inv]
  apply (w.activeRead a ha (fun i => (g i)⁻¹) ht).congr
  intro i
  exact (map_inv ((z i).C.localFactor (z i).main (a i)).read (g i)).trans
    (congrArg Inv.inv ((z i).C.activeRepresentative_read (z i).main (a i) (m i)))

theorem Shown.activeMul
    (m n : ∀ i, ((z i).C.localFactor (z i).main (a i)).H)
    (hm : Spectral.At Γ (fun i => ((z i).C.localFactor (z i).main (a i)).roster) m)
    (hn : Spectral.At Γ (fun i => ((z i).C.localFactor (z i).main (a i)).roster) n) :
    Spectral.At Γ (fun i => ((z i).C.localFactor (z i).main (a i)).roster)
      (fun i => m i * n i) := by
  let g := fun i => (z i).C.activeRepresentative (z i).main (a i) (m i)
  let t := fun i => (z i).C.activeRepresentative (z i).main (a i) (n i)
  have ht : Scan.Table Γ (fun i => (z i).u ((g i).val * (t i).val)) := by
    apply Word.congr ((w.activeRepresentative a ha m hm).mul
      (w.activeRepresentative a ha n hn) w.data.degree)
    intro i
    simp only [g,t,map_mul]
  apply (w.activeRead a ha (fun i => g i * t i) ht).congr
  intro i
  exact (map_mul ((z i).C.localFactor (z i).main (a i)).read (g i) (t i)).trans
    (congrArg₂ (· * ·)
      ((z i).C.activeRepresentative_read (z i).main (a i) (m i))
      ((z i).C.activeRepresentative_read (z i).main (a i) (n i)))

end GI.RAM.First.Quartic.Inflation.Affine.Terminal

