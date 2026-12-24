import GITheory.Group.Classification.Bridge.Geck.Strings

/-!
# The columns of a positive simple root transformation

There is a single correction to the root-string expression. The
column for the opposite root has both a Cartan term and the square
of the parameter at the positive root. The lower transformation
interchanges roots with their negatives.
-/

noncomputable section
namespace GI.Simple.GeckBridge

open RootPairing Geck
open scoped Classical
variable {I M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing I ℤ M N}
  {b : P.Base} {K : Type*} [Field K]

theorem total_cartan (i j : b.support) :
    total i (cartanColumn j K) = (↑|b.cartanMatrix i j| : K) := by
  simp [total, cartanColumn, mul_ite]

theorem total_column (i : b.support) (v : M) : total i (column b K v) = 0 := by
  simp [total, column]

theorem flip_cartan (i : b.support) : flip b K (cartanColumn i K) = cartanColumn i K := by
  funext r
  cases r <;> rfl

theorem flip_column (v : M) : flip b K (column b K v) = column b K (-v) := by
  funext r
  cases r with
  | inl => rfl
  | inr k =>
    rw [flip_right, column, column, P.root_reflectionPerm, P.reflection_apply_self, neg_eq_iff_eq_neg]

variable [Fintype I] [P.IsReduced]

theorem positive_cartan (i j : b.support) (c : K) :
    positive i c (cartanColumn j K) =
      cartanColumn j K + ((↑|b.cartanMatrix i j| : K) * c) • column b K (P.root i) := by
  change step i c _ = _
  funext r
  cases r with
  | inl r =>
    by_cases hr : r = i
    · subst r
      simp [step, cartanColumn, column]
    · simp [step, cartanColumn, column, hr]
  | inr k =>
    simp only [step, total_cartan, translate, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      cartanColumn, column, EmbeddingLike.apply_eq_iff_eq]
    by_cases hk : k = i.val <;> simp [hk, mul_comm]

omit [P.IsReduced] in
theorem rootSum_zero {i : b.support} {j : I} (c : K) (h : P.chainTopCoeff i j = 0) :
    rootSum i c j = column b K (P.root j) := by
  simp [rootSum, h]

theorem positive_column (i : b.support) (c : K) (j : I) :
    positive i c (column b K (P.root j)) = rootSum i c j +
      if j = P.reflectionPerm i i then
        c • cartanColumn i K + c ^ 2 • column b K (P.root i) else 0 := by
  change step i c _ = _
  funext r
  cases r with
  | inl r =>
    by_cases hj : j = P.reflectionPerm i i
    · subst j
      simp only [step, rootSum_left, ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        column, cartanColumn]
      simp
    · simp only [step, rootSum_left, ite_eq_right hj, Pi.add_apply,
        column, EmbeddingLike.apply_eq_iff_eq]
      simp [Ne.symm hj]
  | inr k =>
    by_cases hk : k = i.val
    · subst k
      simp only [step, total_column, Pi.add_apply, rootSum_right, translate, bot_self,
        ite_true, column, EmbeddingLike.apply_eq_iff_eq]
      by_cases hj : j = P.reflectionPerm i i
      · subst j
        simp [cartanColumn, column, Ne.symm (Geck.opposite _ _)]
      · simp [hj, Ne.symm hj]
    · simp only [step, ite_eq_right hk, Pi.add_apply, rootSum_right]
      by_cases hj : j = P.reflectionPerm i i
      · simp [hj, cartanColumn, column, hk]
      · rw [ite_eq_right hj]
        simp

theorem positive_self (i : b.support) (c : K) :
    positive i c (column b K (P.root i)) = column b K (P.root i) := by
  have h : P.chainTopCoeff i i = 0 := by
    rw [← P.chainBotCoeff_reflectionPerm_right]
    exact bot_opposite P i
  rw [positive_column, rootSum_zero c h, ite_eq_right (Ne.symm (Geck.opposite P i)), add_zero]

theorem positive_opposite (i : b.support) (c : K) :
    positive i c (column b K (-P.root i)) = column b K (-P.root i) +
      c • cartanColumn i K + c ^ 2 • column b K (P.root i) := by
  have h : P.chainTopCoeff i (P.reflectionPerm i i) = 0 := by
    rw [P.chainTopCoeff_reflectionPerm_right]
    exact bot_self P i
  rw [← P.reflection_apply_self, ← P.root_reflectionPerm, positive_column, rootSum_zero c h,
    ite_eq_left rfl, add_assoc]

end GI.Simple.GeckBridge
end
