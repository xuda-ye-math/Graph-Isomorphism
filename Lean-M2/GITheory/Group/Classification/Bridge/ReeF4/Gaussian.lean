import GITheory.Group.Classification.Bridge.ReeF4.Reflect
import CFSG.LieType.Chevalley.RankOneGaussian

/-!
# One copy of SL₂ at each node

The Gaussian relations follow from the Geck Weyl and torus calculations.
They define a representation even when the field has two or three elements.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι] [P.IsReduced] {b : P.Base} (i : b.support) {E : Type*} [Field E]

open _root_.CFSG.LieType.Chevalley
open Matrix
open scoped MatrixGroups

private theorem weyl_squared : weyl i (1 : Eˣ) ^ 2 = torus i (-1) := by
  have hw : weyl i (1 : Eˣ) = (weyl i (-1))⁻¹ :=
    eq_inv_iff_mul_eq_one.mpr (weyl_one_neg_one i)
  rw [pow_two, hw, ← _root_.mul_inv_rev]
  change (torus i (-1 : Eˣ))⁻¹ = _
  rw [← torus_inv, inv_neg, inv_one]

private theorem torus_scale (t : Eˣ) (a : E) :
    torus i t * positive i a = positive i (t.val ^ 2 * a) * torus i t := by
  rw [torus_positive, P.pairing_same]
  norm_num

private theorem weyl_gauss (s : E) (hs : s ≠ 0) :
    weyl i 1 * positive i s * weyl i 1 =
      positive i (-s⁻¹) * torus i (Units.mk0 (-s⁻¹) (neg_ne_zero.mpr (inv_ne_zero hs))) *
        weyl i 1 * positive i (-s⁻¹) := by
  have hc (a : E) : torus i (-1 : Eˣ) * positive i a = positive i a * torus i (-1) := by
    rw [torus_scale, Units.val_neg, Units.val_one, neg_sq, one_pow, one_mul]
  rw [weyl_swap, mul_assoc _ (weyl i _) (weyl i _), ← pow_two, weyl_squared,
    rank_one i (neg_ne_zero.mpr hs), inv_neg,
    mul_assoc _ (positive i _) (torus i _), ← hc, ← mul_assoc,
    mul_assoc _ (torus i _) (torus i _), ← torus_mul, mul_neg_one, neg_neg,
    mul_assoc _ (weyl i _) (torus i _), weyl_torus,
    mul_assoc _ (torus i _) (weyl i _), torus_weyl]
  congr 3
  exact Units.ext inv_neg

private theorem upper_eq (s : E) :
    SpecialLinearGroup.transvection (show (0 : Fin 2) ≠ 1 by decide) s = uSL s := by
  apply Subtype.ext
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [SpecialLinearGroup.transvection_coe, coe_uSL]

private theorem lower_eq (s : E) :
    SpecialLinearGroup.transvection (show (1 : Fin 2) ≠ 0 by decide) s = vSL s := by
  apply Subtype.ext
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [SpecialLinearGroup.transvection_coe, coe_vSL]

theorem exists_rank_one (E : Type*) [Field E] :
    ∃ ρ : SL(2,E) →* ((Index b → E) ≃ₗ[E] (Index b → E)),
      (∀ s, ρ (SpecialLinearGroup.transvection (show (0 : Fin 2) ≠ 1 by decide) s) =
        positive i s) ∧
      (∀ s, ρ (SpecialLinearGroup.transvection (show (1 : Fin 2) ≠ 0 by decide) s) =
        negative i s) := by
  let x : Multiplicative E →* ((Index b → E) ≃ₗ[E] (Index b → E)) :=
    { toFun := fun a => positive i a.toAdd
      map_one' := positive_zero i
      map_mul' := fun a b => positive_add i a.toAdd b.toAdd }
  let h : Eˣ →* ((Index b → E) ≃ₗ[E] (Index b → E)) :=
    { toFun := torus i
      map_one' := torus_one i
      map_mul' := torus_mul i }
  obtain ⟨ρ, ⟨hu, _, _⟩, _, _, _, hv, _⟩ :=
    exceptional_rank_one_Gaussian_realization x h (weyl i 1)
      (fun t s => mul_inv_eq_iff_eq_mul.mpr (torus_scale i t s)) (weyl_squared i)
      (fun t => mul_inv_eq_iff_eq_mul.mpr ((weyl_torus i t).trans (torus_weyl i _).symm))
      (weyl_gauss i)
  refine ⟨ρ, fun s => by rw [upper_eq]; exact hu s, fun s => ?_⟩
  rw [lower_eq, hv]
  apply mul_inv_eq_iff_eq_mul.mpr
  change weyl i 1 * positive i (-s) = negative i s * weyl i 1
  rw [weyl_swap, neg_neg]

end GI.Geck.Bruhat
end
