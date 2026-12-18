import GITheory.Group.Height.Outer.Geck.Exponential.Adjoint

/-!
# Audit of the Geck exponential action

Check the integral fourth powers without a characteristic restriction.
In characteristic zero recover the two simple actions on arbitrary
vectors and test invertible conjugation using the full Lie span.
-/

namespace GI.Verify.GeckExponential

open GI.Geck GI.Geck.Bruhat RootPairing Matrix
open scoped Classical

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base} [Fintype ι] [P.IsReduced]
    {K : Type*} [Field K] (i : b.support)

theorem fourth_powers :
    ((GeckConstruction.e i).map (Int.castRingHom K))^4 = 0 ∧
    ((GeckConstruction.f i).map (Int.castRingHom K))^4 = 0 :=
  ⟨E_pow_four K i,F_pow_four K i⟩

variable [CharZero K]

theorem simple_actions (a : K) (x : Index b → K) :
    positive i a x =
      (1 + a • E K i + (a^2/2) • ((E K i)^2) + (a^3/6) • ((E K i)^3)) *ᵥ x ∧
    negative i a x =
      (1 + a • F K i + (a^2/2) • ((F K i)^2) + (a^3/6) • ((F K i)^3)) *ᵥ x := by
  rw [← positive_exp,← negative_exp,matrix_mulVec,matrix_mulVec]
  exact ⟨rfl,rfl⟩

theorem conjugation {g : (Index b → K) ≃ₗ[K] (Index b → K)}
    (hg : g ∈ group b K) (A : Matrix (Index b) (Index b) K) :
    LinearMap.toMatrix' g.toLinearMap * A * LinearMap.toMatrix' g.symm.toLinearMap
      ∈ adjoint b K ↔ A ∈ adjoint b K :=
  group_adjoint_iff hg

theorem action {g : Rep b K} (hg : g ∈ group b K)
    {A : Mat b K} (hA : A ∈ adjoint b K) :
    ∃ B ∈ adjoint b K, ∀ x, B *ᵥ x = g (A *ᵥ g.symm x) := by
  refine ⟨_,group_adjoint hg hA,fun x => ?_⟩
  rw [← mulVec_mulVec,← mulVec_mulVec,matrix_mulVec,matrix_mulVec]
  rfl

#print axioms fourth_powers
#print axioms simple_actions
#print axioms conjugation
#print axioms action
#print axioms GI.Geck.Bruhat.exp_conjugate
#print axioms GI.Geck.Bruhat.exp_conjugate_mem

end GI.Verify.GeckExponential
