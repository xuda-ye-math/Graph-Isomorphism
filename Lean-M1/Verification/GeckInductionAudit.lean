import GITheory.Group.Height.Outer.Geck.Exponential.Induction

/-!
# Audit of finite weight elimination

A single reduction is allowed to modify every strictly higher weight.
The audit instantiates induction with a chosen next matrix at each step.
-/

namespace GI.Verify.GeckInduction

open GI.Geck GI.Geck.Bruhat RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base}
    {K : Type*} [Field K] [Fintype ι]

theorem eliminate (Q : Rep b K → Prop) (one : Q 1)
    (step : ∀ (g : Rep b K) (μ : M), piece μ (matrix g - 1) ≠ 0 →
      (∀ i j, (matrix g - 1) i j ≠ 0 → height b μ ≤ height b (weight b i - weight b j)) →
      ∃ h : Rep b K, piece μ (matrix h - 1) = 0 ∧
        (∀ ν : M, height b ν ≤ height b μ → ν ≠ μ →
          piece ν (matrix h - 1) = piece ν (matrix g - 1)) ∧ (Q h → Q g))
    (g : Rep b K) : Q g := by
  refine matrix_induction Q one ?_ g
  intro x μ hx hμ ih
  obtain ⟨h,hz,he,hq⟩ := step x μ hx hμ
  exact hq (ih h hz he)

#print axioms eliminate
#print axioms GI.Geck.Bruhat.matrix_induction

end GI.Verify.GeckInduction
