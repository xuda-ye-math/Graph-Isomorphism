import GITheory.Group.Classification.Bridge.Classical.Orthogonal
import GITheory.Group.Classification.Bridge.Classical.Radical

/-!
# Three projective orthogonal adapters

Each input is an equivalence in the native orientation with an unbundled
quadratic function. The witnesses below bundle those exact functions on
the original coordinate spaces.
-/

namespace GI.Simple.ClassicalBridge

variable {n : ℕ}

theorem odd_card (n : ℕ) : Fintype.card (Fin n ⊕ Fin n ⊕ Unit) = 2*n+1 := by
  simp
  omega

theorem plus_card (n : ℕ) : Fintype.card (Fin n ⊕ Fin n) = 2*n := by
  simp [two_mul]

theorem minus_card (hn : 1 ≤ n) :
    Fintype.card (Fin (n-1) ⊕ Fin (n-1) ⊕ Fin 2) = 2*n := by
  simp
  omega

variable {T : Type*} [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
  {K : Type} [Field K] [Finite K]

theorem odd (hn : 3 ≤ n)
    (h : Nonempty (T ≃* projective (matrixOmega
      (fun v : Fin n ⊕ Fin n ⊕ Unit → K =>
        ∑ i, v (.inl i) * v (.inr (.inl i)) + v (.inr (.inr ())) ^ 2)))) :
    ProjectiveOrthogonal.{_,0} T := by
  refine orthogonal (oddForm n K) (odd_radical n K) (by rw [odd_card]; omega) ?_
  rwa [funext (odd_apply (n := n) (K := K))]

theorem plus (hn : 4 ≤ n)
    (h : Nonempty (T ≃* projective (matrixOmega
      (fun v : Fin n ⊕ Fin n → K => ∑ i, v (.inl i) * v (.inr i))))) :
    ProjectiveOrthogonal.{_,0} T := by
  refine orthogonal (plusForm n K) (plus_radical n K) (by rw [plus_card]; omega) ?_
  rwa [funext (plus_apply (n := n) (K := K))]

theorem minus (hn : 4 ≤ n) {b c : K} (hc : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    (h : Nonempty (T ≃* projective (matrixOmega
      (fun v : Fin (n-1) ⊕ Fin (n-1) ⊕ Fin 2 → K =>
        ∑ i, v (.inl i) * v (.inr (.inl i)) + v (.inr (.inr 0)) ^ 2 +
        b * v (.inr (.inr 0)) * v (.inr (.inr 1)) + c * v (.inr (.inr 1)) ^ 2)))) :
    ProjectiveOrthogonal.{_,0} T := by
  refine orthogonal (minusForm n b c) (minus_radical n hc)
    (by rw [minus_card (by omega)]; omega) ?_
  rwa [funext (minus_apply (n := n) b c)]

end GI.Simple.ClassicalBridge
