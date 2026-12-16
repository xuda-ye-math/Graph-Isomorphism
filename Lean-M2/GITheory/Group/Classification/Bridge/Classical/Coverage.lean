import GITheory.Group.Classification.Bridge.Classical.Linear
import GITheory.Group.Classification.Bridge.Classical.Unitary
import GITheory.Group.Classification.Bridge.Classical.Quadratic

/-!
# Coverage of the six classical matrix cases

The input lists the six branches obtained by eliminating the native
classical tag, retaining its cardinality equations, excluded parameters
and the direction of its group equivalences. The conclusion is the
classical alternative already used by `ExplicitClassification`.
-/

namespace GI.Simple.ClassicalBridge

open Matrix

theorem coverage {T : Type*} [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
    {n p f : ℕ} (hp : p.Prime) (hf : 1 ≤ f)
    (h :
      ((2 ≤ n ∧ (n,p ^ f) ≠ (2,2) ∧ (n,p ^ f) ≠ (2,3)) ∧
        ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = p ^ f ∧
          Nonempty (T ≃* projective (Subgroup.closure
            {g : GL (Fin n) K | g.val.det = 1}))) ∨
      ((3 ≤ n ∧ (n,p ^ f) ≠ (3,2)) ∧
        ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = (p ^ f) ^ 2 ∧
          Nonempty (T ≃* projective (Subgroup.closure
            {g : GL (Fin n) K | g.val.det = 1 ∧ (g.val.map (· ^ (p ^ f)))ᵀ * g.val = 1}))) ∨
      ((2 ≤ n ∧ (n,p ^ f) ≠ (2,2)) ∧
        ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = p ^ f ∧
          Nonempty (T ≃* projective (Subgroup.closure
            {g : GL (Fin n ⊕ Fin n) K |
              g.valᵀ * Matrix.fromBlocks 0 1 (-1) 0 * g.val = Matrix.fromBlocks 0 1 (-1) 0}))) ∨
      ((3 ≤ n ∧ p ≠ 2) ∧
        ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = p ^ f ∧
          Nonempty (T ≃* projective (matrixOmega
            (fun v : Fin n ⊕ Fin n ⊕ Unit → K =>
              ∑ i, v (.inl i) * v (.inr (.inl i)) + v (.inr (.inr ())) ^ 2)))) ∨
      (4 ≤ n ∧
        ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = p ^ f ∧
          Nonempty (T ≃* projective (matrixOmega
            (fun v : Fin n ⊕ Fin n → K => ∑ i, v (.inl i) * v (.inr i))))) ∨
      (4 ≤ n ∧
        ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = p ^ f ∧
          ∃ b c : K, (∀ s : K, s ^ 2 + b * s + c ≠ 0) ∧
            Nonempty (T ≃* projective (matrixOmega
              (fun v : Fin (n-1) ⊕ Fin (n-1) ⊕ Fin 2 → K =>
                ∑ i, v (.inl i) * v (.inr (.inl i)) + v (.inr (.inr 0)) ^ 2 +
                b * v (.inr (.inr 0)) * v (.inr (.inr 1)) + c * v (.inr (.inr 1)) ^ 2))))) :
    ClassicalFamily T := by
  rcases h with ⟨hn,K,_,_,_,h⟩ | ⟨_,K,_,_,hk,h⟩ | ⟨hn,K,_,_,_,h⟩ |
    ⟨hn,K,_,_,_,h⟩ | ⟨hn,K,_,_,_,h⟩ | ⟨hn,K,_,_,_,b,c,hc,h⟩
  · exact Or.inl (linear hn.1 h)
  · exact Or.inr (Or.inr (Or.inl (unitary hp hf hk h)))
  · exact Or.inr (Or.inl (symplectic hn.1 h))
  · exact Or.inr (Or.inr (Or.inr (odd hn.1 h)))
  · exact Or.inr (Or.inr (Or.inr (plus hn h)))
  · exact Or.inr (Or.inr (Or.inr (minus hn hc h)))

end GI.Simple.ClassicalBridge
