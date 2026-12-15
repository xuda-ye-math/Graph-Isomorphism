import GITheory.Group.Cartan.Length

/-!
# Reflection cannot create mixed signs

If the changed coefficient of a nonnegative vector becomes
negative, erase the original coefficient. The remaining vector has
nonpositive quadratic length by divisibility, so it must vanish.
-/

namespace GI.Cartan

open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℤ} {d c : n → ℤ} {u : ℤ}

def Coherent (c : n → ℤ) : Prop := (∀ i, 0 ≤ c i) ∨ (∀ i, c i ≤ 0)

omit [Fintype n] [DecidableEq n] in
theorem Coherent.neg (h : Coherent c) : Coherent (-c) := by
  rcases h with h|h
  · exact Or.inr (fun i => neg_nonpos.mpr (h i))
  · exact Or.inl (fun i => neg_nonneg.mpr (h i))

theorem move_neg (A : Matrix n n ℤ) (i : n) (c : n → ℤ) :
    move A i (-c) = -move A i c := by
  have he : pairing A (-c) i = -pairing A c i := by
    simp [pairing,Finset.sum_neg_distrib]
  rw [move,move,he,Pi.single_neg]
  abel

structure Admissible (A : Matrix n n ℤ) (d : n → ℤ) (u : ℤ) (c : n → ℤ) : Prop where
  length : energy A d c = 2*u
  divisibility : ∀ i, u ∣ d i * c i
  sign : Coherent c

namespace Metric

variable (h : Metric A d)
include h

theorem initial (i : n) : Admissible A d (d i) (Pi.single i 1) := by
  refine ⟨?_,?_,Or.inl ?_⟩
  · simp [energy,h.cartan.diag]
  · intro j
    by_cases hj : j = i <;> simp [hj]
  · intro j
    by_cases hj : j = i <;> simp [hj]

theorem pairing_upper (hc : ∀ j, 0 ≤ c j) (i : n) : pairing A c i ≤ c i * 2 := by
  rw [pairing,← Finset.add_sum_erase _ _ (Finset.mem_univ i),h.cartan.diag]
  apply add_le_of_nonpos_right
  apply Finset.sum_nonpos
  intro j hj
  exact mul_nonpos_of_nonneg_of_nonpos (hc j) (h.cartan.offDiag_nonpos _ _
    (Finset.ne_of_mem_erase hj))

theorem move_positive (hc : ∀ j, 0 ≤ c j) (hl : energy A d c = 2*u)
    (hd : ∀ j, u ∣ d j * c j) (i : n) : Coherent (move A i c) := by
  by_cases hi : 0 ≤ c i - pairing A c i
  · left
    intro j
    by_cases hj : j = i
    · simpa [move,hj] using hi
    · simpa [move,hj] using hc j
  have hp : 0 < c i := by have := h.pairing_upper hc i; omega
  have hu : 0 < d i * c i := mul_pos (h.positive i) hp
  have hv : u ≤ d i * c i := Int.le_of_dvd hu (hd i)
  have he : c - Pi.single i (c i) = 0 := by
    by_contra hn
    have hh := h.energy_pos hn
    rw [h.energy_sub,hl] at hh
    have ht : c i - pairing A c i ≤ -1 := by omega
    nlinarith [mul_le_mul_of_nonneg_left ht hu.le]
  right
  intro j
  by_cases hj : j = i
  · simp [move,hj]; omega
  · have hh := congrFun he j
    simpa [move,hj] using le_of_eq hh

theorem preserve (hc : Admissible A d u c) (i : n) :
    Admissible A d u (move A i c) := by
  refine ⟨(h.energy_move c i).trans hc.length,h.divides hc.divisibility i,?_⟩
  rcases hc.sign with hs|hs
  · exact h.move_positive hs hc.length hc.divisibility i
  · have hl : energy A d (-c) = 2*u := by
      simpa [energy,mulVec_neg] using hc.length
    have hd : ∀ j, u ∣ d j * (-c) j := fun j => by simpa using hc.divisibility j
    have ha := (h.move_positive (c := -c) (fun j => neg_nonneg.mpr (hs j)) hl hd i).neg
    rwa [move_neg,neg_neg] at ha

end Metric
end GI.Cartan
