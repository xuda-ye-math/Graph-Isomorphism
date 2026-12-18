import GITheory.Group.Height.Outer.Ree.Solvable

/-!
# Checks of the small Ree outer bound

The triangular test, Sylow property and normalized automorphism
calculation are checked directly on the seven-dimensional model.
The final checks apply them to a field of order 27 and to every
family witness, including the field of order three.
-/

namespace GI.Verification.ReeOuterAudit

open GI.Ree GI.Simple GI.Height.OuterBudget

variable {F : Type*} [Field F] [CharP F 3] [Finite F] {π : F ≃+* F}

theorem triangular (hπ : Twist π) (g : group π) :
    g.val.val.IsUpperTriangular ↔ g ∈ Subgroup.normalizer (U hπ : Set (group π)) := by
  constructor
  · intro h
    rw [normalizer_U hπ]
    exact Flag.upper_mem hπ g h
  exact normalizer_upper hπ g

theorem sylow_and_normalization (hπ : Twist π) (a : MulAut (group π)) :
    (∃ S : Sylow 3 (group π), S.toSubgroup = U hπ) ∧
    ∃ g : group π, MulAut.conj g * a ∈ Opposite.pair (U hπ) (H π) := by
  have := H_cyclic π
  have : IsMulCommutative (H π) := IsCyclic.isMulCommutative
  exact ⟨Opposite.sylow_of_complement (U_isPGroup hπ) (torus_coprime π) (normalizer_U hπ),
    Opposite.normalize_torus (U_isPGroup hπ) (torus_coprime π) (normalizer_U hπ) a⟩

theorem standard_positive (m : ℕ) (hm : 0 < m) :
    Subgroup.derivedSeries (Outer (standard m)) 5 = ⊥ := by
  have hq : Nat.card (GaloisField 3 (2*m+1)) = 3^(2*m+1) :=
    GaloisField.card 3 _ (by omega)
  apply GI.Ree.outer_derived (iterate_twist m hq)
  rw [hq]
  exact Nat.pow_le_pow_right (by decide : 0 < 3) (show 3 ≤ 2*m+1 by omega)

theorem first_large : Subgroup.derivedSeries (Outer (standard 1)) 5 = ⊥ :=
  standard_positive 1 (by decide)

theorem family {T : Type} [Group T] [Finite T] (m : ℕ)
    (hq : Nat.card F = 3^(2*m+1)) (e : group (iterateFrobeniusEquiv F 3 m) ≃* T) :
    Low T :=
  Low.of_smallRee ⟨m,F,inferInstance,inferInstance,inferInstance,hq,⟨e⟩⟩

end GI.Verification.ReeOuterAudit

#print axioms GI.Ree.iterate_twist
#print axioms GI.Ree.Frame.mul_alpha
#print axioms GI.Ree.Frame.mul_beta
#print axioms GI.Ree.Frame.mul_gamma
#print axioms GI.Ree.Frame.mul_D
#print axioms GI.Ree.Frame.mul_reversal
#print axioms GI.Ree.frame
#print axioms GI.Ree.Flag.Regular.intertwine
#print axioms GI.Ree.Flag.Regular.cyclic
#print axioms GI.Ree.Flag.fixed_eq_one
#print axioms GI.Ree.Flag.normalized_mem
#print axioms GI.Ree.normalizer_U
#print axioms GI.Ree.centralizer_H_le
#print axioms GI.Height.OuterBudget.Opposite.weyl_outer
#print axioms GI.Height.OuterBudget.SmallRee.kernel
#print axioms GI.Ree.outer_derived
#print axioms GI.Simple.SmallRee.small_or_derived
#print axioms GI.Height.OuterBudget.Low.of_smallRee
#print axioms GI.Height.OuterBudget.Estimates.of_non_smallRee
#print axioms GI.Verification.ReeOuterAudit.triangular
#print axioms GI.Verification.ReeOuterAudit.sylow_and_normalization
#print axioms GI.Verification.ReeOuterAudit.standard_positive
#print axioms GI.Verification.ReeOuterAudit.first_large
#print axioms GI.Verification.ReeOuterAudit.family
