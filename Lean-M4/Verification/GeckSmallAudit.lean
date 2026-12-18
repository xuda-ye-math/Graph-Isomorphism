import GITheory.Group.Height.Outer.Geck.Small.Ambient
import GITheory.Group.Height.Outer.Geck.Small.Transfer

/-!
# Independent checks of the small-field Bruhat bounds

The first two tests retain the explicit order, generator and
automorphism bounds when each field has at most 32 elements.
The third test uses coordinate injections for the two subgroup
orders and checks the result for an arbitrary quotient. A separate
test reads the negative root axes through the transferred chart.
-/

namespace GI.Verification.GeckSmallAudit

open GI.Geck.Bruhat GI.Height.OuterBudget

private theorem binary_log_bound {u n : ℕ} (h : u ≤ 2^n) : Nat.log 2 u ≤ n := by
  have hb := Nat.log_mono_right (b := 2) h
  rwa [Nat.log_pow (by decide : 1 < 2)] at hb

variable {G I : Type*} [Group G] [Finite I] (D : Datum G I) (h : D.Laws)

section Small

variable [Finite G] (gen : D.Generated) (hx : ∀ i, Nat.card (D.X i) ≤ 32)
    (hu : Nat.card D.U ≤ 32^240) (ht : Nat.card D.H ≤ 32^240)
    (hi : Nat.card I ≤ 240) (hr : Nat.card D.simple ≤ 8)

include h gen hx hu ht hi hr

theorem order_and_generators :
    Nat.log 2 (Nat.card G) ≤ 5520 ∧
      ∃ xs : List G, GI.listGroup xs = ⊤ ∧ xs.length ≤ 80 := by
  have ho := D.small_order (k := 5) (D.cells h gen) (fun t => (h.kernel t).mp)
    hu ht hi (by decide) le_rfl
  have he := binary_log_bound ho
  obtain ⟨xs,hg,hl⟩ := D.small_generators (k := 5) gen hx
  exact ⟨he,xs,hg,hl.trans (Nat.mul_le_mul_right _ hr)⟩

theorem quotient_count {T : Type*} [Group T] [Finite T]
    (f : G →* T) (onto : Function.Surjective f) :
    Nat.log 2 (Nat.card (MulAut T)) ≤ 441600 := by
  have hc := D.small_image_aut (k := 5) (D.cells h gen) (fun t => (h.kernel t).mp)
    gen hx hu ht hi hr (by decide) le_rfl f onto
  have he := binary_log_bound hc
  exact he

end Small

include h in
theorem ambient_test {F : Type*} [Field F] [Finite F] (K : Subgroup G) [Finite K]
    (hN : D.N ≤ K) (hx : ∀ i, D.X i ≤ K)
    (w : RootWeights D.H D.X (fun _ => F))
    (u : D.U → {i // D.pos i} → F) (hu : Function.Injective u)
    (t : D.H → I → F) (ht : Function.Injective t)
    (hi : Nat.card I ≤ 240) (hr : Nat.card D.simple ≤ 8) (hq : Nat.card F ≤ 256)
    (gen : Subgroup.closure {x : G | ∃ i : D.simple, x ∈ D.X i ∨ x ∈ D.X (D.neg i)} = K)
    {T : Type} [Group T] [Finite T] (f : K →* T) (onto : Function.Surjective f) :
    Low T := by
  have hp : Nat.card {i // D.pos i} ≤ Nat.card I :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  have h₁ := Nat.card_le_card_of_injective _ hu
  have h₂ := Nat.card_le_card_of_injective _ ht
  rw [Nat.card_fun] at h₁ h₂
  exact D.low_small_quotient h K hN hx w (fun _ => le_rfl)
    (h₁.trans (Nat.pow_le_pow_right Nat.card_pos (hp.trans hi)))
    (h₂.trans (Nat.pow_le_pow_right Nat.card_pos hi)) hi hr hq gen f onto

theorem opposite_lines {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} [Fintype ι] [P.IsReduced] {b : P.Base}
    (s : Coloring b) (K : Type*) [Field K]
    (c : ((splitWeights s K).reindex (fun i : {i // b.IsPos i} => i.val)).Coordinates
      (splitDatum b K).U) (i : {i // ¬ b.IsPos i}) (v : (splitDatum b K).opposite) :
    v.val ∈ (frame b K i.val).root ↔
      ∀ j, j ≠ i → (splitOppositeCoordinates s K c).get v j = 0 :=
  (splitOppositeCoordinates s K c).line i v

#print axioms RootWeights.card_root
#print axioms Datum.representative_order
#print axioms Datum.cell_order
#print axioms Datum.small_order
#print axioms Datum.small_generators
#print axioms Datum.small_aut_power
#print axioms Datum.small_aut_order
#print axioms Datum.low_small_of_cells
#print axioms Datum.low_small
#print axioms Datum.low_small_diagram
#print axioms Datum.small_image_aut
#print axioms Datum.low_small_image
#print axioms Datum.low_small_ambient
#print axioms Datum.low_small_subgroup
#print axioms Datum.low_small_quotient
#print axioms Datum.low_small_diagram_quotient
#print axioms order_and_generators
#print axioms quotient_count
#print axioms ambient_test
#print axioms RootWeights.Coordinates.transfer
#print axioms rootCharacter_pull
#print axioms splitOppositeCoordinates
#print axioms opposite_lines

end GI.Verification.GeckSmallAudit
