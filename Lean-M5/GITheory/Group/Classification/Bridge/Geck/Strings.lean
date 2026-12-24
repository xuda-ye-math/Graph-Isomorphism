import GITheory.Group.Geck.Opposite

/-!
# Reading a divided power by rows or columns

The row formula works backwards from the output root. The column
formula starts at the input root. The same step of a string contributes
in both directions, and its two binomial coefficients agree.
-/

noncomputable section
namespace GI.Simple.GeckBridge

open RootPairing Geck
open scoped Classical
variable {I M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing I ℤ M N}
  [Fintype I] [P.IsReduced] {b : P.Base} {i j k : I} {n : ℕ}

private theorem backward (h : n ≤ P.chainBotCoeff i k) :
    let j := (prev P i)^[n] k
    P.root k = P.root j + n • P.root i ∧
      P.chainBotCoeff i k = P.chainBotCoeff i j + n ∧
      P.chainTopCoeff i j = P.chainTopCoeff i k + n := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    have hp : 0 < P.chainBotCoeff i k := by omega
    have he := prev_spec hp
    have hb := bot_prev hp
    have hi := P.linearIndependent_of_add_mem_range_root' (i := i) (j := prev P i k) ⟨k, he⟩
    have ht := chainTopCoeff_of_add hi (k := k) (he.trans (add_comm _ _))
    obtain ⟨hr, h₁, h₂⟩ := ih (k := prev P i k) (by omega)
    simp only [Function.iterate_succ_apply]
    refine ⟨?_, by omega, by omega⟩
    rw [he, hr, succ_nsmul]
    abel

private theorem forward (h : n ≤ P.chainTopCoeff i j)
    (he : P.root k = P.root j + n • P.root i) :
    n ≤ P.chainBotCoeff i k ∧ (prev P i)^[n] k = j := by
  induction n generalizing k with
  | zero =>
    rw [zero_smul, add_zero] at he
    exact ⟨Nat.zero_le _, P.root.injective he⟩
  | succ n ih =>
    have hi : LinearIndependent ℤ ![P.root i, P.root j] := by
      by_contra hn
      rw [chainTopCoeff_of_not_linearIndependent hn] at h
      omega
    obtain ⟨p, hp⟩ := (P.root_add_nsmul_mem_range_iff_le_chainTopCoeff hi).mpr
      (show n ≤ P.chainTopCoeff i j by omega)
    have hr : P.root k = P.root i + P.root p := by
      rw [he, hp, succ_nsmul]
      abel
    obtain ⟨hb, hx⟩ := ih (by omega) hp
    rw [Function.iterate_succ_apply, prev_of_add hr, bot_of_add hr]
    exact ⟨Nat.succ_le_succ hb, hx⟩

variable {K : Type*} [Field K]

private theorem entry (i j k : I) (n : ℕ) (c : K) :
    (if n ≤ P.chainTopCoeff i j then
      (((P.chainBotCoeff i j + n).choose n : K) * c ^ n) *
        (if P.root k = P.root j + n • P.root i then 1 else 0) else 0) =
      c ^ n * ((P.chainBotCoeff i k).choose n *
        (if P.root ((prev P i)^[n] k) = P.root j then 1 else 0)) := by
  by_cases h : n ≤ P.chainTopCoeff i j ∧ P.root k = P.root j + n • P.root i
  · obtain ⟨hb, hp⟩ := forward h.1 h.2
    have h₁ := (backward hb).2.1
    rw [hp] at h₁
    rw [ite_eq_left h.1, ite_eq_left h.2, hp, ite_eq_left rfl, h₁, mul_one, mul_one, mul_comm]
  have hl : (if n ≤ P.chainTopCoeff i j then
      (((P.chainBotCoeff i j + n).choose n : K) * c ^ n) *
        (if P.root k = P.root j + n • P.root i then 1 else 0) else 0) = 0 := by
    split
    · rename_i hn
      rw [ite_eq_right (fun he => h ⟨hn, he⟩), mul_zero]
    · rfl
  rw [hl]
  by_cases hb : n ≤ P.chainBotCoeff i k
  · have hn : P.root ((prev P i)^[n] k) ≠ P.root j := by
      intro he
      have hp := P.root.injective he
      obtain ⟨hr, _, ht⟩ := backward hb
      rw [hp] at hr ht
      exact h ⟨by omega, hr⟩
    rw [ite_eq_right hn, mul_zero, mul_zero]
  · rw [Nat.choose_eq_zero_of_lt (by omega : P.chainBotCoeff i k < n), Nat.cast_zero,
      zero_mul, mul_zero]

def column (b : P.Base) (K : Type*) [Field K] (v : M) : Index b → K
  | .inl _ => 0
  | .inr k => if P.root k = v then 1 else 0

def cartanColumn (i : b.support) (K : Type*) [Field K] : Index b → K
  | .inl j => if j = i then 1 else 0
  | .inr _ => 0

def rootSum (i : b.support) (c : K) (j : I) : Index b → K :=
  ∑ n ∈ Finset.range (P.chainTopCoeff i j + 1),
    (((P.chainBotCoeff i j + n).choose n : K) * c ^ n) •
      column b K (P.root j + n • P.root i)

omit [P.IsReduced] in
theorem rootSum_left (i : b.support) (c : K) (j : I) (r : b.support) :
    rootSum i c j (.inl r) = 0 := by
  simp [rootSum, Finset.sum_apply, column]

theorem rootSum_right (i : b.support) (c : K) (j k : I) :
    rootSum i c j (.inr k) = translate i c (column b K (P.root j)) k := by
  have ht : P.chainTopCoeff i j ≤ 3 := by
    let _ := torsionFree P
    have := P.chainBotCoeff_add_chainTopCoeff_le_three (i := i) (j := j)
    omega
  have hs : Finset.range (P.chainTopCoeff i j + 1) =
      (Finset.range 4).filter (fun n => n ≤ P.chainTopCoeff i j) := by
    ext n
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    omega
  simp only [rootSum, hs, Finset.sum_filter, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    column, entry (P := P) i.val j k]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Function.iterate_succ_apply,
    Function.iterate_zero_apply, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one,
    pow_zero, one_mul, pow_one, translate, column]
  rfl

end GI.Simple.GeckBridge
end
