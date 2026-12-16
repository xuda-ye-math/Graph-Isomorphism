import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Moving.Address
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Moving.Representatives

/-!
# Reading a quotient element and recovering its original permutation

The quotient roster is the ordered image of the representative list.
The forward lookup uses equality of cosets and the backward lookup
uses uniqueness of each roster entry. Both directions preserve the
chosen word for the identity as well.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open GI.Vector.Coordinates.Decompose.Effective
open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.Vector.Coordinates

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}
    (w : Shown Γ z) [∀ i, Nontrivial (z i).M.V]


namespace Point

theorem activeListing {d : ℕ} (z : Point d) [Nontrivial z.M.V] (a : z.C.activeSlots) :
    Listing (z.C.localFactor z.main a).roster :=
  ⟨z.uniqueFactor a,(z.C.localFactor z.main a).full⟩

theorem sameActive {d : ℕ} (z : Point d) [Nontrivial z.M.V] (a : z.C.activeSlots)
    (g t : SlotOrbit.Fix z.C.activePerm a) :
    g * t⁻¹ ∈ (ProjectiveImage.image (z.C.activeMotion a)).ker ↔
      (z.C.localFactor z.main a).read g = (z.C.localFactor z.main a).read t := by
  erw [← z.C.activeRead_ker z.main a,map_mul,map_inv,mul_inv_eq_one]

end Point

include w

variable (a : ∀ i, (z i).C.activeSlots)
    (ha : Spectral.At Γ (fun i => (z i).C.activeRows) a)

include ha

theorem Shown.activeRepresentative
    (m : ∀ i, ((z i).C.localFactor (z i).main (a i)).H)
    (hm : Spectral.At Γ (fun i => ((z i).C.localFactor (z i).main (a i)).roster) m) :
    Scan.Table Γ (fun i => (z i).u ((z i).C.activeRepresentative (z i).main (a i) (m i)).val) := by
  have h := hm.fromMap (xs := fun i => (z i).C.activeRepresentatives (a i))
    (f := fun i => ((z i).C.localFactor (z i).main (a i)).read)
    (a := fun i => (z i).C.activeRepresentative (z i).main (a i) (m i))
    (fun i => (z i).C.activeRoster (z i).main (a i)) (fun i => (z i).uniqueFactor (a i))
    (fun i => (z i).C.activeRepresentative_mem (z i).main (a i) (m i))
    (fun i => (z i).C.activeRepresentative_read (z i).main (a i) (m i))
  exact h.readPerm (fun i g => (z i).u g.val) w.data.degree (w.activeRepresentatives a ha)

theorem Shown.activeRead
    (g : ∀ i, SlotOrbit.Fix (z i).C.activePerm (a i))
    (hg : Scan.Table Γ (fun i => (z i).u (g i).val)) :
    Spectral.At Γ (fun i => ((z i).C.localFactor (z i).main (a i)).roster)
      (fun i => ((z i).C.localFactor (z i).main (a i)).read (g i)) := by
  let s : ∀ i, List (SlotOrbit.Fix (z i).C.activePerm (a i)) := fun i =>
    (z i).C.activeRepresentatives (a i)
  let n := fun i => (s i).length
  let f := fun i (g : SlotOrbit.Fix (z i).C.activePerm (a i)) => (z i).u g.val
  let t := fun q : Σ i, Fin (n i) => (s q.1).get q.2
  have h := w.activeRepresentatives a ha
  have hl := Atom.Probe.count (l := s) (f := f) h
  have ht := Atom.Probe.entries (l := s) (f := f) h w.data.degree
  refine Spectral.At.locateMap (xs := s)
    (f := fun i => ((z i).C.localFactor (z i).main (a i)).read)
    (fun i => (z i).C.activeRoster (z i).main (a i))
    (fun i => (z i).activeListing (a i)) hl ?_
  have H := w.layers.liftFin n
  have hm : Scan.Table (Γ.bindFin n) (fun q =>
      (z q.1).u ((t q).val * (g q.1).val⁻¹)) := by
    apply Word.congr (ht.mul ((hg.liftFin n).inv H.data.degree) H.data.degree)
    intro q
    simp only [f,t,map_mul,map_inv]
  apply (H.activeKernel (fun q => a q.1) (ha.liftFin n) (fun q => t q * (g q.1)⁻¹) hm).congr
  exact fun q => congrArg bit (propext ((z q.1).sameActive (a q.1) (t q) (g q.1)))

end GI.RAM.First.Quartic.Inflation.Affine.Terminal

