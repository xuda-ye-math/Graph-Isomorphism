import GITheory.FPT.Classification
import GITheory.FPT.Ledger
import GITheory.FPT.Outer
import GITheory.Abelian.Heavy.Normalizer.Dimension
import GITheory.Group.Height.Outer.Order.Classified

/-!
# Normalizer bounds from the explicit model list

The sole classification hypothesis is exhaustion by the concrete
simple-group models. Rounding the resulting constants up to powers
of two gives integer bounds for both outcomes of the factor test.
-/

namespace GI.Abelian.Heavy.Normalizer

open GI.Height GI.Linear Subgroup

variable {K F V : Type} [Group K] [Finite K] [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [Finite V] {σ : K →* (V ≃ₗ[F] V)}
    {w : ℕ} (main : GI.CFSG.Factors)

include main

theorem classified_bounds (hf : Function.Injective σ) (hi : Irreducible σ)
    (hw : Nat.card V ≤ 2^w) : Bounds K (Nat.card V) ((2^37 * GI.CFSG.Scale.factor)*w) := by
  have h := bounds main.outer_order hf hi hw
  have := GI.CFSG.Scale.outerPower_le
  have := GI.CFSG.Scale.factor_pos
  have he := Nat.mul_le_mul_right w (by omega : 290+4*GI.CFSG.Scale.outerPower ≤ (2^37 * GI.CFSG.Scale.factor))
  exact ⟨fun N _ hs => (h.small N hs).trans he,
    fun N _ hl => (h.large N hl).trans he,
    h.abelian.trans (Nat.pow_le_pow_right (by decide) he)⟩

theorem classified_prime {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    {ρ : K →* (V ≃ₗ[ZMod p] V)} (hf : Function.Injective ρ) (hi : Irreducible ρ) :
    Bounds K (Nat.card V) ((2^37 * GI.CFSG.Scale.factor)*(Module.finrank (ZMod p) V * Nat.clog 2 p)) :=
  classified_bounds main hf hi (card_prime p V)

theorem classified_alternative (hf : Function.Injective σ) (hi : Irreducible σ)
    (hw : Nat.card V ≤ 2^w) :
    (mass K ≤ (2^38 * GI.CFSG.Scale.factor)*w ∧ ∀ E : Subgroup K, ∀ _ : E.Normal, ¬ Accept E) ∨
    ∃ E : Subgroup K, ∃ _ : E.Characteristic, Accept E ∧
      Nat.card (center E) ≤ Nat.card V ∧
      mass (K ⧸ E) + mass (center E) ≤ (2^37 * GI.CFSG.Scale.factor)*w ∧
      mass (K ⧸ E) + Nat.clog 2 (Nat.card (center E)) ≤ (2^37 * GI.CFSG.Scale.factor)*w := by
  have := GI.CFSG.Scale.outerPower_le
  have := GI.CFSG.Scale.factor_pos
  rcases alternative main.outer_order hf hi hw with ⟨hm,h⟩|⟨E,he,ha,hz,hm⟩
  · rw [← mul_assoc] at hm
    exact Or.inl ⟨hm.trans (Nat.mul_le_mul_right _ (by omega)),h⟩
  exact Or.inr ⟨E,he,ha,hz,hm.trans (Nat.mul_le_mul_right _ (by omega)),
    (accepted_bits main.outer_order hf hi hw ha).trans (Nat.mul_le_mul_right _ (by omega))⟩

end GI.Abelian.Heavy.Normalizer
