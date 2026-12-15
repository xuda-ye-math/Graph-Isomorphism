import GITheory.Abelian.Heavy.Dual.Bound
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Binary logarithms of the dual orders
-/

namespace GI.Abelian.Heavy.Normalizer

open GI.Linear Subgroup

private theorem log_power {m n r s : ℕ} (hm : 0 < m) (h : m ^ r ≤ n ^ s) :
    r * Real.logb 2 m ≤ s * Real.logb 2 n := by
  rw [← Real.logb_pow,← Real.logb_pow]
  exact Real.logb_le_logb_of_le (by norm_num)
    (pow_pos (Nat.cast_pos.mpr hm) _) (by exact_mod_cast h)

/-- The product bound, including multiplicities over the commuting division ring. -/
theorem dual_log {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [Finite V]
    {H : Subgroup (V ≃ₗ[F] V)} (hi : Irreducible H.subtype) (N : Subgroup H) [N.Normal] :
    Real.logb 2 (Nat.card N) * Real.logb 2 (Nat.card (centralizer (N : Set H))) ≤
      (Real.logb 2 (Nat.card V)) ^ 2 := by
  obtain ⟨r,s,hr,hs,hN,hC⟩ := dual_powers hi N
  have h := mul_le_mul (log_power Nat.card_pos hN) (log_power Nat.card_pos hC)
    (mul_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg (by norm_num)
      (Nat.one_le_cast.mpr Nat.card_pos)))
    (mul_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg (by norm_num)
      (Nat.one_le_cast.mpr Nat.card_pos)))
  rw [mul_mul_mul_comm,mul_mul_mul_comm (s : ℝ),mul_comm (s : ℝ) (r : ℝ),← pow_two] at h
  exact (mul_le_mul_iff_right₀ (mul_pos (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr hs))).mp h

end GI.Abelian.Heavy.Normalizer
