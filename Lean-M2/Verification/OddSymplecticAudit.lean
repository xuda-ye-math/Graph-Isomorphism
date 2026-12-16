import GITheory.Group.Height.Outer.Orthogonal.Odd.Solvable

/-!
# Audit of odd orthogonal groups in characteristic two

Check the full group before passing to the commutator subgroup modulo
its own center. The small binary parameters use an order inequality.
The outer-group and subgroup-height conclusions are written explicitly.
-/

namespace GI.Verify.OddSymplectic

open Matrix GI.Orthogonal GI.Height.OuterBudget.Quad

local instance {T : Type*} [Group T] : (MulAut.conj (G := T)).range.Normal :=
  GI.Simple.inner_normal T

universe v
variable {F V : Type v} [Field F] [Finite F] [AddCommGroup V] [Module F V]
    [Finite V] {Q : QuadraticForm F V}

theorem full_group {n : ℕ} (hQ : Q.radical = ⊥) (hc : (2 : F) = 0)
    (hd : Module.finrank F V = 2 * (n+1) + 1) :
    Nonempty (symplecticGroup (Fin (n+1)) F ≃* group Q) ∧
      ((2 < Nat.card F ∨ 5 < Module.finrank F V) → ⁅group Q,group Q⁆ = group Q) := by
  obtain ⟨e,h⟩ := OddSpace.matrix_model hQ hc hd
  refine ⟨e,fun hs => ?_⟩
  have := h hs
  exact Subgroup.commutator_eq_self

theorem reduction {T : Type*} [Group T] (hQ : Q.radical = ⊥)
    (hn : 3 ≤ Module.finrank F V) (hd : ¬ Q.polarBilin.Nondegenerate)
    (e : (↥⁅group Q,group Q⁆ ⧸ Subgroup.center ↥⁅group Q,group Q⁆) ≃* T) :
    (2 : F) = 0 ∧ Odd (Module.finrank F V) ∧
      ((Nat.card F = 2 ∧ Module.finrank F V ≤ 5 ∧ Nat.card T ≤ 2^25) ∨
        ∃ (n : ℕ) (K : Type v) (_ : Field K) (_ : Finite K),
          Nonempty ((symplecticGroup (Fin (n+1)) K ⧸
            Subgroup.center (symplecticGroup (Fin (n+1)) K)) ≃* T)) := by
  obtain ⟨hc,ho⟩ := OddSpace.singular hQ hd
  exact ⟨hc,ho,odd_characteristic_two Q hQ hn hc ho e⟩

set_option exponentiation.threshold 625 in
theorem outer {T : Type*} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    (hQ : Q.radical = ⊥) (hn : 3 ≤ Module.finrank F V) (hc : (2 : F) = 0)
    (ho : Odd (Module.finrank F V))
    (e : (↥⁅group Q,group Q⁆ ⧸ Subgroup.center ↥⁅group Q,group Q⁆) ≃* T) :
    (Nat.card F = 2 ∧ Module.finrank F V ≤ 5 ∧
        Nat.card (MulAut T ⧸ (MulAut.conj (G := T)).range) ≤ 2^625) ∨
      Subgroup.derivedSeries (MulAut T ⧸ (MulAut.conj (G := T)).range) 2 = ⊥ :=
  odd_outer hQ hn hc ho e

theorem local_height {S : Type} [Group S] [Finite S] [IsSimpleGroup S] [Group.IsPerfect S]
    (hQ : Q.radical = ⊥) (hn : 3 ≤ Module.finrank F V) (hd : ¬ Q.polarBilin.Nondegenerate)
    (e : (↥⁅group Q,group Q⁆ ⧸ Subgroup.center ↥⁅group Q,group Q⁆) ≃* S)
    (D : Subgroup (MulAut S ⧸ (MulAut.conj (G := S)).range)) :
    GI.Height.height D ≤ 2^26 := by
  obtain ⟨hc,ho⟩ := OddSpace.singular hQ hd
  exact GI.Height.height.le_iff.mpr (odd_fits hQ hn hc ho e D)

#print axioms full_group
#print axioms reduction
#print axioms outer
#print axioms local_height
#print axioms OddSpace.generated
#print axioms OddSpace.perfect
#print axioms polar_singular
#print axioms odd_low
#print axioms singular_low

end GI.Verify.OddSymplectic
