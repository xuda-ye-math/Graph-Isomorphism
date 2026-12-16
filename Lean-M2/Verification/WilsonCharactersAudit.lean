import GITheory.Group.Height.Outer.Wilson.Datum.Characters
import GITheory.Group.Height.Outer.Wilson.Kernel.Layers

/-!
# Checks of the concrete torus characters

Two multipliers can be prescribed exactly when they agree at equal
roots and are inverse at opposite roots. On a nonidentity root
element, the fixed point condition reads off the first multiplier,
including when the element has only a second parameter.
-/

namespace GI.Verification.WilsonCharactersAudit

open GI.Wilson

variable {F : Type*} [Field F] [CharP F 2] [Finite F] {τ : F ≃+* F} (hτ : Twist τ)

theorem pair_criterion (i j : Fin 16) (u v : Fˣ) :
    (∃ h : H τ, (rootData hτ).χ i h = u ∧ (rootData hτ).χ j h = v) ↔
      (i = j → u = v) ∧ (i+8 = j → u⁻¹ = v) := by
  constructor
  · rintro ⟨h,rfl,rfl⟩
    exact ⟨by rintro rfl; rfl,by rintro rfl; exact (rootData_opposite hτ i h).symm⟩
  rintro ⟨same,opp⟩
  obtain ⟨t,ht⟩ := (rootData hτ).onto i u
  by_cases hs : i = j
  · exact ⟨t,ht,by rw [← hs,ht,same hs]⟩
  by_cases ho : i+8 = j
  · exact ⟨t,ht,by rw [← ho,rootData_opposite,ht,opp ho]⟩
  by_cases hi : i.val < 8 ↔ j.val < 8
  · exact rootData_pair hτ i j hi hs u v
  have opposite : ∀ k : Fin 16, (k+8).val < 8 ↔ ¬ k.val < 8 := by decide
  have sign : i.val < 8 ↔ (j+8).val < 8 := by
    rw [opposite]
    tauto
  have hne : i ≠ j + 8 := by
    rintro rfl
    exact ho ((by decide : ∀ k : Fin 16, k+8+8=k) j)
  obtain ⟨h,hu,hv⟩ := rootData_pair hτ i (j+8) sign hne u v⁻¹
  rw [rootData_opposite,inv_inj] at hv
  exact ⟨h,hu,hv⟩

theorem centralizes_iff (i : Fin 16) (a b : Fˣ) (x : group τ)
    (hx : x ∈ X hτ i) (hne : x ≠ 1) :
    torus τ a b * x.val = x.val * torus τ a b ↔ charAt τ i a b = 1 := by
  have h := (rootData hτ).fixes_iff i (torusEquiv τ (a,b)) hx hne
  rw [rootData_eval,mul_inv_eq_iff_eq_mul] at h
  exact (Subtype.ext_iff).symm.trans h

theorem second_parameter (i : Fin 16) (a b : F) :
    elem hτ i a b ^ 2 = elem hτ i 0 (a * τ a) :=
  (rootData hτ).square i a b

#print axioms rootCharacter
#print axioms rootCharacter_eval
#print axioms rootCharacter_onto
#print axioms rootCharacter_scale
#print axioms rootData
#print axioms rootData_eval
#print axioms rootData_opposite
#print axioms rootData_pair
#print axioms pair_criterion
#print axioms centralizes_iff
#print axioms second_parameter

end GI.Verification.WilsonCharactersAudit
