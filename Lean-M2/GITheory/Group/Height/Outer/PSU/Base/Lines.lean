import GITheory.Group.Height.Outer.PSU.Base.Action

/-!
# Isotropic lines and fixed-field projective coordinates

Every nonzero isotropic vector is a multiple of a vector from the fixed
field in the skew basis. Two such representatives span the same line
precisely when they already span the same line over the fixed field.
-/

namespace GI.Height.OuterBudget.Unitary.RankOne

open GI.Hermitian GI.ClassicalGroup Matrix

variable {F : Type*} [Field F] [StarRing F] {a z : F}

theorem entries_of_cross (v : Fin 2 → F) (h : star (v 0) * v 1 = star (v 1) * v 0) :
    ∃ (c : F) (_ : c ≠ 0) (x : Fin 2 → fixed F), v = c • entries x := by
  by_cases h₀ : v 0 = 0
  · by_cases h₁ : v 1 = 0
    · refine ⟨1,one_ne_zero,0,?_⟩
      funext i
      fin_cases i <;> simp [entries,h₀,h₁]
    refine ⟨v 1,h₁,![0,1],?_⟩
    funext i
    fin_cases i <;> simp [entries,h₀]
  have ht : star (v 1 / v 0) = v 1 / v 0 := by
    rw [star_div₀,div_eq_div_iff (star_ne_zero.mpr h₀) h₀,← h,mul_comm]
  let t : fixed F := ⟨_,ht⟩
  refine ⟨v 0,h₀,![1,t],?_⟩
  funext i
  fin_cases i <;> simp [entries,t,mul_div_cancel₀ _ h₀]

variable (hz : star z ≠ z) (ha : star a * a = -1)

include hz ha

theorem isotropic_iff (v : Fin 2 → F) :
    pairing starRingAut v v = 0 ↔
      ∃ (c : F) (_ : c ≠ 0) (x : Fin 2 → fixed F), v = c • vector a z x := by
  obtain ⟨w,rfl⟩ := (plane_bijective hz ha).2 v
  rw [pairing_plane hz ha,mul_eq_zero,or_iff_right (sub_ne_zero.mpr (Ne.symm hz)),sub_eq_zero]
  constructor
  · intro h
    obtain ⟨c,hc,x,he⟩ := entries_of_cross w h
    exact ⟨c,hc,x,by rw [he,mulVec_smul]; rfl⟩
  rintro ⟨c,_,x,he⟩
  rw [vector,← mulVec_smul] at he
  rw [(plane_bijective hz ha).1 he]
  simp only [entries,Pi.smul_apply,smul_eq_mul,star_mul,fixed_star]
  ring

theorem same_line_iff (x y : Fin 2 → fixed F) :
    (∃ c : F, c ≠ 0 ∧ vector a z x = c • vector a z y) ↔
      ∃ d : fixed F, d ≠ 0 ∧ x = d • y := by
  constructor
  · rintro ⟨c,hc,he⟩
    by_cases h : y = 0
    · subst y
      have hv : vector a z 0 = 0 := mulVec_zero _
      rw [hv,smul_zero] at he
      exact ⟨1,one_ne_zero,by rw [one_smul]; exact vector_injective hz ha (he.trans hv.symm)⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    have hi' : (y i : F) ≠ 0 := fun h₀ => hi (Subtype.ext h₀)
    have he' := he
    rw [vector,vector,← mulVec_smul] at he'
    have hx : (x i : F) = c * (y i : F) := congrFun ((plane_bijective hz ha).1 he') i
    have hd : ((x i / y i : fixed F) : F) = c := by
      change (x i : F) / y i = c
      rw [hx,mul_div_cancel_right₀ _ hi']
    refine ⟨x i / y i,fun h₀ => hc (hd.symm.trans (congrArg Subtype.val h₀)),?_⟩
    apply vector_injective hz ha
    rw [vector_smul,hd,he]
  rintro ⟨d,hd,rfl⟩
  exact ⟨d,fun h => hd (Subtype.ext h),vector_smul a z d y⟩

end GI.Height.OuterBudget.Unitary.RankOne
