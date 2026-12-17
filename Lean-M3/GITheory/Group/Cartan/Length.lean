import Mathlib.LinearAlgebra.Matrix.Cartan.Realisation

/-!
# Signed coefficients in a finite Cartan realization

The quadratic length of a simple root is twice its diagonal
weight. Each coordinate times its own diagonal weight remains
divisible by the initial weight under all simple reflections.
-/

namespace GI.Cartan

open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℤ} {d c : n → ℤ}

def pairing (A : Matrix n n ℤ) (c : n → ℤ) (i : n) : ℤ := ∑ j, c j * A j i

def move (A : Matrix n n ℤ) (i : n) (c : n → ℤ) : n → ℤ :=
  c - Pi.single i (pairing A c i)

def energy (A : Matrix n n ℤ) (d c : n → ℤ) : ℤ :=
  c ⬝ᵥ (A * diagonal d) *ᵥ c

structure Metric (A : Matrix n n ℤ) (d : n → ℤ) : Prop where
  cartan : A.IsFiniteCartan
  positive : ∀ i, 0 < d i
  definite : (A * diagonal d).PosDef

theorem metric (h : A.IsFiniteCartan) : ∃ d, Metric A d := by
  obtain ⟨d,hd,hs⟩ := h.transpose.exists_posDef
  exact ⟨d,h,hd,by rw [← PosDef.transpose_iff]; simpa using hs⟩

namespace Metric

variable (h : Metric A d)
include h

theorem symm (i j : n) : A i j * d j = A j i * d i := by
  simpa using h.definite.isHermitian.isSymm.apply j i

theorem dot (i : n) (c : n → ℤ) :
    ((A * diagonal d) *ᵥ c) i = pairing A c i * d i := by
  rw [mulVec_apply_eq_sum,pairing,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_diagonal,h.symm i j]
  ring

theorem energy_sub (c : n → ℤ) (i : n) (a : ℤ) :
    energy A d (c - Pi.single i a) =
      energy A d c + 2 * d i * a * (a - pairing A c i) := by
  let S := A * diagonal d
  have hs : S.IsSymm := h.definite.isHermitian.isSymm
  have hx : Pi.single i a ⬝ᵥ S *ᵥ Pi.single i a = a * (a * (2 * d i)) := by
    simp [S,h.cartan.diag]
  unfold energy
  rw [mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,
    hs.dotProduct_mulVec_comm (y := Pi.single i a),hx,single_dotProduct,h.dot]
  ring

theorem energy_move (c : n → ℤ) (i : n) : energy A d (move A i c) = energy A d c := by
  rw [move,h.energy_sub,sub_self,mul_zero,add_zero]

theorem energy_pos (hc : c ≠ 0) : 0 < energy A d c := by
  simpa [energy] using h.definite.dotProduct_mulVec_pos hc

theorem divides {u : ℤ} (hc : ∀ j, u ∣ d j * c j) (i j : n) :
    u ∣ d j * move A i c j := by
  by_cases he : j = i
  · subst j
    rw [move,Pi.sub_apply,Pi.single_eq_same,mul_sub]
    apply dvd_sub (hc i)
    rw [pairing,Finset.mul_sum]
    apply Finset.dvd_sum
    intro k _
    have hs : d i * (c k * A k i) = d k * c k * A i k := by
      rw [show d i * (c k * A k i) = c k * (A k i * d i) by ring,h.symm]
      ring
    rw [hs]
    exact dvd_mul_of_dvd_left (hc k) _
  · simpa [move,he] using hc j

end Metric
end GI.Cartan
