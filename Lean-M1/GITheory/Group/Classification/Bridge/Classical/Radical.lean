import GITheory.Group.Classification.Bridge.Classical.Forms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Trivial radicals in the three native quadratic spaces

A radical vector vanishes in both halves of every hyperbolic pair.
The remaining component is isotropic, so the unary square or the
irreducible binary polynomial removes it. This argument uses no
division by two.
-/

namespace GI.Simple.ClassicalBridge

open QuadraticMap

variable {K : Type} [Field K] {n : ℕ}

theorem plus_radical (n : ℕ) (K : Type) [Field K] :
    (plusForm n K).radical = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  obtain ⟨hz,h⟩ := mem_radical_iff'.mp hv
  rw [plus_apply] at hz
  funext j
  cases j with
  | inl i =>
    simpa [plus_apply,Pi.single_apply,mul_add,mul_ite,Finset.sum_add_distrib,hz]
      using h (Pi.single (.inr i) 1)
  | inr i =>
    simpa [plus_apply,Pi.single_apply,add_mul,ite_mul,Finset.sum_add_distrib,hz]
      using h (Pi.single (.inl i) 1)

private theorem tail_radical {D : Type} [DecidableEq D]
    (Q : QuadraticForm K (Fin n ⊕ Fin n ⊕ D → K))
    (R : (D → K) → K) (h0 : R 0 = 0) (hr : ∀ w, R w = 0 → w = 0)
    (he : ∀ v, Q v = ∑ i, v (.inl i) * v (.inr (.inl i)) + R (fun i => v (.inr (.inr i)))) :
    Q.radical = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  obtain ⟨hz,h⟩ := mem_radical_iff'.mp hv
  rw [he] at hz
  have hl (i : Fin n) : v (.inl i) = 0 := by
    have hh := h (Pi.single (.inr (.inl i)) 1)
    simp [he,Pi.single_apply,mul_add,mul_ite,Finset.sum_add_distrib,
      show (fun _ : D => (0 : K)) = 0 from rfl,h0] at hh
    rwa [add_right_comm,hz,zero_add] at hh
  have hw : (fun i => v (.inr (.inr i))) = 0 :=
    hr _ (by simpa [hl] using hz)
  funext j
  rcases j with i|i|i
  · exact hl i
  · have hh := h (Pi.single (.inl i) 1)
    simpa [he,Pi.single_apply,add_mul,ite_mul,Finset.sum_add_distrib,hl,hw,
      show (fun _ : D => (0 : K)) = 0 from rfl,h0] using hh
  · exact congrFun hw i

theorem odd_radical (n : ℕ) (K : Type) [Field K] :
    (oddForm n K).radical = ⊥ := by
  refine tail_radical _ (fun w => w () ^ 2) (by simp) ?_ odd_apply
  intro w hw
  funext i
  cases i
  exact sq_eq_zero_iff.mp hw

theorem binary_anisotropic {b c : K} (hc : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    (w : Fin 2 → K) (hw : w 0 ^ 2 + b * w 0 * w 1 + c * w 1 ^ 2 = 0) : w = 0 := by
  by_cases hz : w 1 = 0
  · have h0 : w 0 = 0 := by simpa [hz] using hw
    funext i
    fin_cases i
    · exact h0
    · exact hz
  exfalso
  apply hc (w 0 / w 1)
  field_simp
  ring_nf at hw ⊢
  exact hw

theorem minus_radical (n : ℕ) {b c : K} (hc : ∀ s : K, s ^ 2 + b * s + c ≠ 0) :
    (minusForm n b c).radical = ⊥ := by
  refine tail_radical _ _ (by simp) (binary_anisotropic hc) ?_
  intro v
  rw [minus_apply]
  simp only [add_assoc]

end GI.Simple.ClassicalBridge
