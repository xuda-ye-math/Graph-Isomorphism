import GITheory.Group.Classification.Bridge.Classical.Coverage
import GITheory.Group.Classification.Explicit

/-!
# Expanded checks for the classical matrix adapters

The input quotients in this audit explicitly intersect with the
ambient range of the scalar homomorphism. The quadratic test takes
the subgroup commutator in GL before forming the quotient.
-/

namespace GI.Verify.ClassicalBridge

open GI.Simple GI.Simple.ClassicalBridge Matrix
open scoped MatrixGroups

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
    {T : Type} [Group T] [IsSimpleGroup T] [Group.IsPerfect T] {n p f : ℕ}

local instance ambient_normal :
    ((GeneralLinearGroup.scalar I).range : Subgroup (GL I K)).Normal := by
  rw [← GeneralLinearGroup.center_eq_range_scalar]
  infer_instance

theorem scalar_kernel (H : Subgroup (GL I K))
    (e : T ≃* (H ⧸ (GeneralLinearGroup.scalar I).range.subgroupOf H)) :
    (GeneralLinearGroup.scalar I).range.subgroupOf H = Subgroup.center H ∧
      Nonempty ((H ⧸ Subgroup.center H) ≃* T) :=
  ⟨scalars_eq_center e,center_quotient (MulEquiv.refl H) ⟨e⟩⟩

theorem projective_quadratic (Q : QuadraticForm K (I → K))
    (h : let S := Subgroup.closure {g : GL I K |
          ∀ v : I → K, Q (Matrix.mulVec (g : Matrix I I K) v) = Q v}
         let D := ⁅S,S⁆
         Nonempty (T ≃* (D ⧸ (GeneralLinearGroup.scalar I).range.subgroupOf D))) :
    let D := ⁅Orthogonal.group Q,Orthogonal.group Q⁆
    Nonempty ((D ⧸ Subgroup.center D) ≃* T) :=
  center_quotient
    ((columns.symm.subgroupMap _).trans (MulEquiv.subgroupCongr (omega_map Q))) h

theorem dimensions (K : Type) [Field K] (hn : 4 ≤ n) :
    Module.finrank K (Fin n ⊕ Fin n ⊕ Unit → K) = 2*n+1 ∧
    Module.finrank K (Fin n ⊕ Fin n → K) = 2*n ∧
    Module.finrank K (Fin (n-1) ⊕ Fin (n-1) ⊕ Fin 2 → K) = 2*n := by
  simp only [Module.finrank_pi,odd_card,plus_card,minus_card (show 1 ≤ n by omega),and_self]

theorem radical_tests (n : ℕ) {b c : K} (hc : ∀ s : K, s ^ 2 + b * s + c ≠ 0) :
    (oddForm n K).radical = ⊥ ∧ (plusForm n K).radical = ⊥ ∧
    (minusForm n b c).radical = ⊥ :=
  ⟨odd_radical n K,plus_radical n K,minus_radical n hc⟩

variable [Finite K]

theorem linear_test (hn : 2 ≤ n)
    (h : let H := Subgroup.closure {g : GL (Fin n) K | (g : Matrix (Fin n) (Fin n) K).det = 1}
         Nonempty (T ≃* (H ⧸ (GeneralLinearGroup.scalar (Fin n)).range.subgroupOf H))) :
    ∃ (m : ℕ) (F : Type) (_ : Field F) (_ : Finite F), Nonempty (PSL(m+2,F) ≃* T) :=
  linear hn h

theorem symplectic_test (hn : 2 ≤ n)
    (h : let J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K := Matrix.fromBlocks 0 1 (-1) 0
         let H := Subgroup.closure {g : GL (Fin n ⊕ Fin n) K |
           (g : Matrix _ _ K)ᵀ * J * (g : Matrix _ _ K) = J}
         Nonempty (T ≃* (H ⧸ (GeneralLinearGroup.scalar (Fin n ⊕ Fin n)).range.subgroupOf H))) :
    ∃ (m : ℕ) (F : Type) (_ : Field F) (_ : Finite F),
      Nonempty ((symplecticGroup (Fin (m+1)) F ⧸
        Subgroup.center (symplecticGroup (Fin (m+1)) F)) ≃* T) :=
  symplectic hn h

theorem unitary_test (hp : p.Prime) (hf : 1 ≤ f) (hk : Nat.card K = (p ^ f) ^ 2)
    (h : let H := Subgroup.closure {g : GL (Fin n) K |
           (g : Matrix (Fin n) (Fin n) K).det = 1 ∧
           ((g : Matrix (Fin n) (Fin n) K).map (· ^ (p ^ f)))ᵀ * (g : Matrix (Fin n) (Fin n) K) = 1}
         Nonempty (T ≃* (H ⧸ (GeneralLinearGroup.scalar (Fin n)).range.subgroupOf H))) :
    ∃ (m : ℕ) (F : Type) (_ : Field F) (_ : StarRing F) (_ : Finite F),
      (∃ z : F, star z ≠ z) ∧ Nonempty ((specialUnitaryGroup (Fin m) F ⧸
        Subgroup.center (specialUnitaryGroup (Fin m) F)) ≃* T) :=
  unitary hp hf hk h

/-- Test the final case of coverage at the exact project disjunction. -/
theorem target (hp : p.Prime) (hf : 1 ≤ f) (hn : 4 ≤ n) (hk : Nat.card K = p ^ f)
    {b c : K} (hc : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    (h : let I := Fin (n-1) ⊕ Fin (n-1) ⊕ Fin 2
         let Q := fun v : Fin (n-1) ⊕ Fin (n-1) ⊕ Fin 2 → K =>
           ∑ i, v (.inl i) * v (.inr (.inl i)) + v (.inr (.inr 0)) ^ 2 +
           b * v (.inr (.inr 0)) * v (.inr (.inr 1)) + c * v (.inr (.inr 1)) ^ 2
         let S := Subgroup.closure {g : GL I K | ∀ v, Q (g.val *ᵥ v) = Q v}
         let D := ⁅S,S⁆
         Nonempty (T ≃* (D ⧸ (GeneralLinearGroup.scalar I).range.subgroupOf D))) :
    NaturalAlternating T ∨ ClassicalFamily T ∨ ExceptionalModel T := by
  refine Or.inr (Or.inl (coverage (n := n) hp hf ?_))
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ⟨hn,K,inferInstance,inferInstance,hk,b,c,hc,h⟩))))

end GI.Verify.ClassicalBridge

#print axioms GI.Verify.ClassicalBridge.scalar_kernel
#print axioms GI.Verify.ClassicalBridge.projective_quadratic
#print axioms GI.Verify.ClassicalBridge.dimensions
#print axioms GI.Verify.ClassicalBridge.radical_tests
#print axioms GI.Verify.ClassicalBridge.linear_test
#print axioms GI.Verify.ClassicalBridge.symplectic_test
#print axioms GI.Verify.ClassicalBridge.unitary_test
#print axioms GI.Verify.ClassicalBridge.target
#print axioms GI.Simple.ClassicalBridge.scalars_eq_center
#print axioms GI.Simple.ClassicalBridge.center_quotient
#print axioms GI.Simple.ClassicalBridge.matrix_center_quotient
#print axioms GI.Simple.ClassicalBridge.linear
#print axioms GI.Simple.ClassicalBridge.symplectic_iff
#print axioms GI.Simple.ClassicalBridge.symplectic
#print axioms GI.Simple.ClassicalBridge.power_moved
#print axioms GI.Simple.ClassicalBridge.unitary
#print axioms GI.Simple.ClassicalBridge.columns_apply
#print axioms GI.Simple.ClassicalBridge.isometries_map
#print axioms GI.Simple.ClassicalBridge.omega_map
#print axioms GI.Simple.ClassicalBridge.orthogonal
#print axioms GI.Simple.ClassicalBridge.binary_anisotropic
#print axioms GI.Simple.ClassicalBridge.odd
#print axioms GI.Simple.ClassicalBridge.plus
#print axioms GI.Simple.ClassicalBridge.minus
#print axioms GI.Simple.ClassicalBridge.coverage
