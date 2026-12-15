import GITheory.Group.Ree.Action.Weights.Scale

/-!
# Regularity of the first torus character

The first root multiplier parametrizes the torus by all field units.
Writing that multiplier as `a`, the second and third multipliers are
`a * π(a)^3` and `a^2 * π(a)^3`, respectively.
-/

namespace GI.Ree

variable {F : Type*} [Field F] (π : F ≃+* F)

theorem scalar_mul (t u : Fˣ) : scalar π (t * u) = scalar π t * scalar π u := by
  simp [scalar,map_mul,mul_pow,div_eq_mul_inv]
  ring

theorem scalar_mul_scalarBeta (t : Fˣ) : scalar π t * scalarBeta π t = t.val := by
  unfold scalar scalarBeta
  field_simp

variable {π : F ≃+* F}

/-- The first torus character, viewed as a permutation of the field units. -/
def scalarEquiv (hπ : Twist π) : Fˣ ≃* Fˣ where
  toFun t := Units.mk0 (scalar π t) (scalar_ne_zero π t)
  invFun a := Units.mk0 (a.val ^ 2 * (π a.val) ^ 3) (by simp)
  left_inv t := Units.ext (scalar_inverse hπ t)
  right_inv a := by
    apply Units.ext
    change (a.val ^ 2 * (π a.val) ^ 3) ^ 2 / (π (a.val ^ 2 * (π a.val) ^ 3)) ^ 3 = a.val
    rw [map_mul,map_pow,hπ.cube]
    field_simp
  map_mul' t u := Units.ext (scalar_mul π t u)

theorem scalarEquiv_apply (hπ : Twist π) (t : Fˣ) :
    (scalarEquiv hπ t).val = scalar π t := rfl

theorem scalarEquiv_symm_apply (hπ : Twist π) (a : Fˣ) :
    ((scalarEquiv hπ).symm a).val = a.val ^ 2 * (π a.val) ^ 3 := rfl

theorem scalarBeta_of_scalar (hπ : Twist π) (t : Fˣ) :
    scalarBeta π t = scalar π t * (π (scalar π t)) ^ 3 := by
  apply mul_left_cancel₀ (scalar_ne_zero π t)
  rw [scalar_mul_scalarBeta,← mul_assoc,← pow_two,scalar_inverse hπ]

theorem scalar_regular (hπ : Twist π) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃! t : Fˣ, scalar π t * x = y := by
  obtain ⟨t,ht⟩ := scalar_surjective hπ (y/x) (div_ne_zero hy hx)
  refine ⟨t,(eq_div_iff hx).mp ht,fun u hu => scalar_injective hπ ?_⟩
  exact ((eq_div_iff hx).mpr hu).trans ht.symm

end GI.Ree
