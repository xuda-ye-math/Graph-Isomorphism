import GITheory.Group.Height.Outer.PSU.Base.Lines

/-!
# Transitivity on isotropic lines in the unitary plane

Complete a nonzero fixed-field column to a determinant-one matrix. The
intertwining identity transports the resulting action to the isotropic
lines over the larger field.
-/

namespace GI.Height.OuterBudget.Unitary

open Matrix GI.Hermitian GI.ClassicalGroup
open scoped MatrixGroups

namespace RankOne

theorem first_column {k : Type*} [Field k] (x : Fin 2 → k) (hx : x ≠ 0) :
    ∃ g : SL(2,k), g • ![1,0] = x := by
  have h (b d : k) (hd : x 0 * d - b * x 1 = 1) :
      ∃ g : SL(2,k), g • ![1,0] = x := by
    let M : Matrix (Fin 2) (Fin 2) k := !![x 0,b;x 1,d]
    have hm : M.det = 1 := by rw [det_fin_two]; exact hd
    refine ⟨⟨M,hm⟩,?_⟩
    change M *ᵥ ![1,0] = x
    funext i
    fin_cases i <;> simp [M,mulVec,dotProduct,Fin.sum_univ_two]
  by_cases h₀ : x 0 = 0
  · have h₁ : x 1 ≠ 0 := by
      intro hz
      apply hx
      funext i
      fin_cases i <;> simp [h₀,hz]
    exact h (-(x 1)⁻¹) 0 (by rw [mul_zero,neg_mul,inv_mul_cancel₀ h₁,zero_sub,neg_neg])
  exact h 0 (x 0)⁻¹ (by rw [mul_inv_cancel₀ h₀,zero_mul,sub_zero])

theorem column_transitive {k : Type*} [Field k] {x y : Fin 2 → k}
    (hx : x ≠ 0) (hy : y ≠ 0) : ∃ g : SL(2,k), g • x = y := by
  obtain ⟨s,hs⟩ := first_column x hx
  obtain ⟨t,ht⟩ := first_column y hy
  exact ⟨t*s⁻¹,by rw [mul_smul,← hs,inv_smul_smul,ht]⟩

end RankOne

variable {F : Type*} [Field F] [StarRing F] [Finite F] {z : F} (hz : star z ≠ z)

theorem rankOneProjective_mk (g : SL(2,fixed F)) :
    rankOneProjective hz (QuotientGroup.mk g) = QuotientGroup.mk (rankOneEquiv hz g) := rfl

open RankOne

theorem rankOne_transitive {v w : Fin 2 → F} (hv : v ≠ 0) (hw : w ≠ 0)
    (h₁ : pairing starRingAut v v = 0) (h₂ : pairing starRingAut w w = 0) :
    ∃ (g : SL(2,fixed F)) (c : F), c ≠ 0 ∧ (rankOneEquiv hz g).val *ᵥ v = c • w := by
  let a := Classical.choose (norm_neg_one hz)
  have ha : star a * a = -1 := Classical.choose_spec (norm_neg_one hz)
  obtain ⟨b,hb,x,rfl⟩ := (isotropic_iff hz ha v).mp h₁
  obtain ⟨d,hd,y,rfl⟩ := (isotropic_iff hz ha w).mp h₂
  have h₀ : vector a z 0 = 0 := mulVec_zero _
  have hx : x ≠ 0 := fun h => hv (by rw [h,h₀,smul_zero])
  have hy : y ≠ 0 := fun h => hw (by rw [h,h₀,smul_zero])
  obtain ⟨g,hg⟩ := column_transitive hx hy
  refine ⟨g,b/d,div_ne_zero hb hd,?_⟩
  change (equiv hz ha g).val *ᵥ _ = _
  rw [mulVec_smul,vector_action,hg,smul_smul,div_mul_cancel₀ _ hd]

end GI.Height.OuterBudget.Unitary
