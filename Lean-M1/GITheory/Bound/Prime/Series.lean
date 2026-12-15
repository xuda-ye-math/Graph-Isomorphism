import GITheory.Bound.Prime.Scalar
import GITheory.Table.Fixed.Coordinates.Numbering

/-!
# Prime-order chief factors on a quotient cover

Use the finite-group characterization of supersolvability by prime
chief factors. A normal interval above the cover denominator has a
top chief step. Its image in the quotient has the very same order.
-/

namespace GI.Faithful

open Subgroup ChiefStep

def Supersolvable (G : Type) [Group G] : Prop :=
  ∀ (M U : Subgroup G) [M.Normal] [U.Normal], ChiefStep M U →
    (Nat.card (sectionGroup M U)).Prime

namespace PrimeStep

variable {G H : Type} [Group G] [Group H] {M U : Subgroup G}
    [hm : M.Normal] [hu : U.Normal] (q : G →* H) (hq : Function.Surjective q)

include hq in
theorem map_chief (h : ChiefStep M U) (hk : q.ker ≤ M) :
    let _ := hm.map q hq
    let _ := hu.map q hq
    ChiefStep (M.map q) (U.map q) := by
  intro _ _
  have hlo : (M.map q).comap q = M := comap_map_eq_self hk
  have hhi : (U.map q).comap q = U := comap_map_eq_self (hk.trans h.strict.le)
  constructor
  · apply lt_of_le_not_ge (map_mono h.strict.le)
    intro he
    have hx := comap_mono (f := q) he
    rw [hlo,hhi] at hx
    exact h.strict.not_ge hx
  intro K hn hl hr
  have ht := (comap_mono (f := q) hl)
  have hb := (comap_mono (f := q) hr)
  rw [hlo] at ht
  rw [hhi] at hb
  rw [← map_comap_eq_self_of_surjective hq K]
  exact (h.gap _ (hn.comap q) ht hb).imp
    (fun he => congrArg (Subgroup.map q) he) (fun he => congrArg (Subgroup.map q) he)

omit hu in
theorem section_card (hl : M ≤ U) :
    Nat.card M * Nat.card (sectionGroup M U) = Nat.card U := by
  have h := Tables.Fixed.Numbering.order (QuotientGroup.mk' M) U
    ((QuotientGroup.ker_mk' M).le.trans hl)
  rwa [QuotientGroup.ker_mk'] at h

variable [Finite G]

include hq in
theorem prime_of_image (hs : Supersolvable H) (h : ChiefStep M U) (hk : q.ker ≤ M) :
    (Nat.card (sectionGroup M U)).Prime := by
  let _ := hm.map q hq
  let _ := hu.map q hq
  have hh := map_chief q hq h hk
  have he : Nat.card (sectionGroup M U) = Nat.card (sectionGroup (M.map q) (U.map q)) := by
    apply Nat.mul_left_cancel (Nat.card_pos (α := M))
    rw [section_card h.strict.le,← Tables.Fixed.Numbering.order q M hk,Nat.mul_assoc,
      section_card hh.strict.le,Tables.Fixed.Numbering.order q U (hk.trans h.strict.le)]
  rw [he]
  exact hs _ _ hh

omit hm hu in
theorem maximal_normal (h : M < U) [M.Normal] [U.Normal] :
    ∃ K : Subgroup G, ∃ _ : K.Normal, M ≤ K ∧ ChiefStep K U := by
  have : Finite (Subgroup G) :=
    Finite.of_injective (fun K : Subgroup G => (K : Set G)) SetLike.coe_injective
  let s := {K : Subgroup G | K.Normal ∧ M ≤ K ∧ K < U}
  obtain ⟨K,⟨hn,hb,hk⟩,hmax⟩ := (Set.toFinite s).exists_maximal
    ⟨M,inferInstance,le_rfl,h⟩
  refine ⟨K,hn,hb,hk,?_⟩
  intro N hN hkn hnu
  rcases hnu.eq_or_lt with he|hl
  · exact Or.inr he
  exact Or.inl (le_antisymm (hmax ⟨hN,hb.trans hkn,hl⟩ hkn) hkn)

include hq in
theorem upper_prime (hs : Supersolvable H) (h : M < U) (hk : q.ker ≤ M) :
    ∃ K : Subgroup G, ∃ _ : K.Normal, M ≤ K ∧ K < U ∧
      (Nat.card (sectionGroup K U)).Prime := by
  obtain ⟨K,hn,hl,hc⟩ := maximal_normal h
  exact ⟨K,hn,hl,hc.strict,prime_of_image q hq hs hc (hk.trans hl)⟩

end PrimeStep
end GI.Faithful
