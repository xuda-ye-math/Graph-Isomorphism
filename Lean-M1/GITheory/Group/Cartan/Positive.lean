import Mathlib.LinearAlgebra.Matrix.Cartan.Realisation

/-!
# An integer factorization test for finite Cartan matrices

We verify a weighted square decomposition. The triangular factor is
injective by its diagonal, and each square has a positive coefficient.
All finite tests use only integer arithmetic.
-/

namespace GI.Cartan

open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℤ} {d c : n → ℤ}

theorem diagonal_positive (h : ∀ i, 0 < d i) : (diagonal d).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos (isHermitian_diagonal _)
  intro x hx
  rw [star_trivial,dotProduct]
  apply Finset.sum_pos'
  · intro i _
    rw [mulVec_diagonal,mul_left_comm]
    exact mul_nonneg (h i).le (mul_self_nonneg _)
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    refine ⟨i,Finset.mem_univ _,?_⟩
    rw [mulVec_diagonal,mul_left_comm]
    exact mul_pos (h i) (mul_self_pos.mpr hi)

variable [LinearOrder n]

theorem gram_positive {B : Matrix n n ℤ} (ht : ∀ i j, j < i → B i j = 0)
    (hn : ∀ i, B i i ≠ 0) (hd : ∀ i, 0 < d i) : (Bᵀ * diagonal d * B).PosDef := by
  have he : B.IsUpperTriangular := fun i j h => ht i j h
  have hb : B.det ≠ 0 := by
    rw [det_of_isUpperTriangular he]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (diagonal_positive hd).conjTranspose_mul_mul_same (mulVec_injective_of_det_ne_zero hb)

end GI.Cartan

namespace GI.Cartan

open Matrix
variable {r : ℕ}

def Test (A L : Matrix (Fin r) (Fin r) ℤ) (d w : Fin r → ℤ) : Prop :=
  ∀ i, A i i = 2 ∧ L i i ≠ 0 ∧ 0 < d i ∧ 0 < w i ∧
    ∀ j, (i ≠ j → A i j ≤ 0) ∧ (A i j = 0 ↔ A j i = 0) ∧
      (j < i → L i j = 0) ∧
      d i * A i j = ∑ k, L k i * w k * L k j

theorem Test.finite {A L : Matrix (Fin r) (Fin r) ℤ} {d w : Fin r → ℤ}
    (h : Test A L d w) : A.IsFiniteCartan := by
  have hl (i j) := (h i).2.2.2.2 j
  refine ⟨⟨fun i => (h i).1,fun i j => (hl i j).1,fun i j => (hl i j).2.1⟩,
    d,fun i => (h i).2.2.1,?_⟩
  have he : diagonal d * A = Lᵀ * diagonal w * L := by
    ext i j
    rw [diagonal_mul,Matrix.mul_apply]
    simpa only [mul_diagonal,transpose_apply] using (hl i j).2.2.2
  rw [he]
  intro x hx
  have hp := gram_positive (fun i j => (hl i j).2.2.1) (fun i => (h i).2.1)
    (fun i => (h i).2.2.2.1)
  simpa only [star_trivial] using hp.dotProduct_mulVec_pos hx

end GI.Cartan
