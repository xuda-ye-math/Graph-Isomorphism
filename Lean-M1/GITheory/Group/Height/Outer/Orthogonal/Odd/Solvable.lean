import GITheory.Group.Height.Outer.Orthogonal.Odd.Projective
import GITheory.Group.Height.Outer.PSp.Solvable

/-!
# Outer bounds for odd orthogonal groups in characteristic two

The full symplectic theorem gives derived length at most two outside
the two small binary parameters. For those parameters the order of the
outer group is at most two to the power 625. Both estimates bound the
height of every outer subgroup without a classification assumption.
-/

namespace GI.Height.OuterBudget.Quad

open GI.Orthogonal GI.Simple Module

universe u v

variable {F V : Type v} [Field F] [Finite F] [AddCommGroup V] [Module F V] [Finite V]
  {Q : QuadraticForm F V}

set_option exponentiation.threshold 625 in
theorem odd_outer {T : Type u} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    (hQ : Q.radical = ⊥) (hn : 3 ≤ finrank F V) (hc : (2 : F) = 0) (ho : Odd (finrank F V))
    (e : (omegaGroup Q ⧸ Subgroup.center (omegaGroup Q)) ≃* T) :
    (Nat.card F = 2 ∧ finrank F V ≤ 5 ∧ Nat.card (Outer T) ≤ 2^625) ∨
      Subgroup.derivedSeries (Outer T) 2 = ⊥ := by
  rcases odd_characteristic_two Q hQ hn hc ho e with ⟨hf,hd,ht⟩|h
  · exact Or.inl ⟨hf,hd,(Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective
      (inner T))).trans (aut_square ht)⟩
  exact Or.inr h.outer_derived

variable {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]

set_option exponentiation.threshold 625 in
theorem odd_fits (hQ : Q.radical = ⊥) (hn : 3 ≤ finrank F V)
    (hc : (2 : F) = 0) (ho : Odd (finrank F V))
    (e : (omegaGroup Q ⧸ Subgroup.center (omegaGroup Q)) ≃* T) :
    Fits T (2^26) := by
  rcases odd_outer hQ hn hc ho e with ⟨_,_,h⟩|h
  · have hh := Nat.log_mono_right (b := 2) h
    rw [Nat.log_pow (by decide : 1 < 2)] at hh
    exact Fits.of_log ((Nat.mul_le_mul_left multiplier hh).trans (by decide))
  exact fun U => (Fits.of_derived h U).mono (by decide)

theorem odd_low (hQ : Q.radical = ⊥) (hn : 3 ≤ finrank F V)
    (hc : (2 : F) = 0) (ho : Odd (finrank F V))
    (e : (omegaGroup Q ⧸ Subgroup.center (omegaGroup Q)) ≃* T) :
    Low T :=
  ⟨2^26,(show (2^26)^2 ≤ 256*2^64 by decide).trans (Nat.mul_le_mul_left _ (le_max_left _ _)),
    odd_fits hQ hn hc ho e⟩

theorem singular_low (hQ : Q.radical = ⊥) (hn : 3 ≤ finrank F V)
    (hd : ¬ Q.polarBilin.Nondegenerate)
    (e : (omegaGroup Q ⧸ Subgroup.center (omegaGroup Q)) ≃* T) :
    Low T := by
  obtain ⟨hc,ho⟩ := OddSpace.singular hQ hd
  exact odd_low hQ hn hc ho e

end GI.Height.OuterBudget.Quad
