import GITheory.Group.Ree.Action.Weights.Centralizer
import GITheory.Group.Ree.Action.Weights.Frame
import GITheory.Group.Ree.Action.Weights.Regularity

/-!
# Independent checks for the small Ree torus

The first test checks regularity directly on the alpha matrices. The
second expands the centralizer condition into elementwise commutation
with each torus parameter. The last tests specialize the Weyl action
and the exterior-square equations to the defining Frobenius iterate.
-/

namespace GI.Verification.ReeWeightsAudit

open GI.Ree
open scoped Matrix

variable {F : Type*} [Field F] {π : F ≃+* F}

theorem regular_alpha (hπ : Twist π) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃! t : Fˣ, D π t * alpha π x = alpha π y * D π t := by
  obtain ⟨t,ht,hu⟩ := scalar_regular hπ hx hy
  refine ⟨t,?_,fun u he => hu u ?_⟩
  · simpa only [ht] using scale_alpha hπ t x
  change D π u * alpha π x = alpha π y * D π u at he
  rw [scale_alpha hπ] at he
  have he' : alpha π (scalar π u * x) = alpha π y :=
    (D_unit π u).isRegular.right he
  exact congrArg (fun M : Mat F => M 1 2) he'

variable [CharP F 3] [Finite F] {m : ℕ}

theorem centralizer_test (hq : Nat.card F = 3 ^ (2*m+1)) (hs : 27 ≤ Nat.card F)
    (g : group (iterateFrobeniusEquiv F 3 m)) :
    (∀ t, GI.Ree.diagonal (iterateFrobeniusEquiv F 3 m) t * g =
      g * GI.Ree.diagonal (iterateFrobeniusEquiv F 3 m) t) ↔
      ∀ i j, i ≠ j → g.val.val i j = 0 := by
  let σ := iterateFrobeniusEquiv F 3 m
  rw [← mem_centralizer_H_iff (iterate_twist m hq) hs,Subgroup.mem_centralizer_iff]
  constructor
  · intro h k hk
    obtain ⟨t,rfl⟩ := (mem_H σ k).mp hk
    exact h t
  exact fun h t => h _ (diagonal_mem_H σ t)

theorem weyl_test (m : ℕ) (t : Fˣ) :
    let σ := iterateFrobeniusEquiv F 3 m
    Nat.card (H σ) = Nat.card F - 1 ∧
      weyl σ * GI.Ree.diagonal σ t * weyl σ = GI.Ree.diagonal σ t⁻¹ := by
  let σ := iterateFrobeniusEquiv F 3 m
  refine ⟨H_card σ,?_⟩
  have he := weyl_inverts σ _ (diagonal_mem_H σ t)
  rwa [weyl_inv,← diagonal_inv] at he

theorem frame_test (hq : Nat.card F = 3 ^ (2*m+1)) (t : Fˣ) :
    let σ := iterateFrobeniusEquiv F 3 m
    let A := D σ t * (reversal F).val
    Frame σ (A 0) (A 1) := by
  let σ := iterateFrobeniusEquiv F 3 m
  have h := ((Frame.identity σ).mul_D (iterate_twist m hq) t).mul_reversal
  rw [Matrix.vecMul_vecMul,Matrix.vecMul_vecMul] at h
  let A := D σ t * (reversal F).val
  change Frame σ (((1 : Mat F) * A) 0) (((1 : Mat F) * A) 1) at h
  rwa [one_mul] at h

#print axioms GI.Ree.diagonalEquiv
#print axioms GI.Ree.H_cyclic
#print axioms GI.Ree.H_card
#print axioms GI.Ree.scalarEquiv
#print axioms GI.Ree.scalar_regular
#print axioms GI.Ree.scalarBeta_of_scalar
#print axioms GI.Ree.scale_alpha
#print axioms GI.Ree.scale_beta
#print axioms GI.Ree.weights_injective_of_order
#print axioms GI.Ree.exists_injective_weights
#print axioms GI.Ree.centralizer_diagonal
#print axioms GI.Ree.mem_centralizer_H_iff
#print axioms GI.Ree.centralizer_H_abelian
#print axioms GI.Ree.weyl_mul
#print axioms GI.Ree.weyl_inverts
#print axioms GI.Ree.Frame.mul_D
#print axioms GI.Ree.Frame.mul_reversal
#print axioms regular_alpha
#print axioms centralizer_test
#print axioms weyl_test
#print axioms frame_test

end GI.Verification.ReeWeightsAudit
