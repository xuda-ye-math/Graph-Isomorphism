import GITheory.Group.Height.Outer.Geck.Mixed.Characters

/-!
# Checks for torus separation

The minor test includes arbitrary cyclic subgroups. The field test
uses the field-size threshold in the height argument. The root group
test checks simultaneous square images and injectivity on each side.
-/

namespace GI.Verification.GeckSeparationAudit

open RootPairing GI.Geck.Bruhat GI.Geck.Bruhat.Mixed

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} (b : P.Base)

theorem at_order {G : Type*} [Group G] (t : G) {i j : ι}
    (h : ¬ (orderOf t : ℤ) ∣ 4 - P.pairing i j * P.pairing j i) :
    ∃ k l : b.support, ∃ m n : ℤ,
      (t ^ m) ^ P.pairing i k * (t ^ n) ^ P.pairing i l = 1 ∧
      (t ^ m) ^ P.pairing j k * (t ^ n) ^ P.pairing j l ≠ 1 := by
  obtain ⟨k,l,ht⟩ := separation_of_minor P b t i j h
  exact ⟨k,l,-P.pairing i l,P.pairing i k,ht⟩

variable [Finite ι] [P.IsReduced] (K : Type*) [Field K] [Finite K]

theorem distinct_positive (hq : 32 < Nat.card K) {i j : ι}
    (hi : b.IsPos i) (hj : b.IsPos j) (hij : i ≠ j) :
    ∃ k l : b.support, ∃ t s : Kˣ,
      t ^ P.pairing i k * s ^ P.pairing i l = 1 ∧
      t ^ P.pairing j k * s ^ P.pairing j l ≠ 1 := by
  apply separation P b K hq i j hij
  intro he
  rw [P.root_eq_neg_iff.mp he] at hi
  exact (Base.IsPos.neg_iff_not b j).mp hi hj

theorem groups {G : Type*} [Group G] {H : Subgroup G} {X : ι → Subgroup G}
    (w : RootWeights H X (fun _ => K))
    (h : ∀ k : b.support, ∀ t : Kˣ, ∃ a : H, ∀ i, w.χ i a = t ^ P.pairing i k)
    (hq : 5 < Nat.card K) :
    (∀ i (t : Kˣ), ∃ a : H, w.χ i a = t ^ 2) ∧
    Function.Injective (fun i : {i // b.IsPos i} => X i.val) ∧
    Function.Injective (fun i : {i // ¬b.IsPos i} => X i.val) := by
  obtain ⟨hs,hp,hn⟩ := w.simple_sides b h hq
  exact ⟨hs,hp.injective,hn.injective⟩

#print axioms at_order
#print axioms distinct_positive
#print axioms groups
#print axioms extend_dvd
#print axioms minor_dvd
#print axioms minor_bounds
#print axioms minor_not_dvd
#print axioms separation_of_minor
#print axioms separation_of_order
#print axioms separation_small
#print axioms separation
#print axioms all_coroots
#print axioms RootWeights.simple_squares
#print axioms RootWeights.simple_separated
#print axioms RootWeights.simple_sides

end GI.Verification.GeckSeparationAudit
