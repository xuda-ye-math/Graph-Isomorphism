import GITheory.Group.Wilson.Action.Torus.Scale
import GITheory.Group.Wilson.Action.Torus.Weyl
import GITheory.Group.Wilson.Action.Torus.Opposite

/-!
# Checks for Wilson's split torus

Recover torus elements from two concrete columns. Check the simple
root multipliers by an explicit inverse formula independent of the
finite determinant check. Test uniqueness for two negative roots
and specialize the cardinality to the defining Frobenius twist.
-/

namespace GI.Verification.WilsonTorus

open GI.Wilson GI.Wilson.Point

variable {F : Type*} [Field F] {τ : F ≃+* F}

theorem inverse_parameters (hτ : Twist τ) (u v : Fˣ) :
    let w := u * image τ v / v
    let b := w^3 * image τ w ^ 2
    shortChar τ (v*b) b = u ∧ (v*b) / b = v := by
  dsimp only
  constructor
  · apply Units.ext
    simp [shortChar,image_apply,hτ u,hτ v]
    field_simp
  exact mul_div_cancel_right _ _

theorem negative_pair [Finite F] (hτ : Twist τ) (u v : Fˣ) :
    ∃! t : Fˣ × Fˣ, charAt τ 11 t.1 t.2 = u ∧ charAt τ 12 t.1 t.2 = v := by
  obtain ⟨a,b,hu,hv⟩ := charAt_pair_same hτ 11 12 (by decide) (by decide) u v
  refine ⟨(a,b),⟨hu,hv⟩,?_⟩
  rintro ⟨c,d⟩ ⟨hc,hd⟩
  apply charAt_pair_injective hτ 3 4 (by decide) (by decide) (by decide)
  have h₃ (s t : Fˣ) : charAt τ 11 s t = (charAt τ 3 s t)⁻¹ :=
    charAt_opposite hτ 3 s t
  have h₄ (s t : Fˣ) : charAt τ 12 s t = (charAt τ 4 s t)⁻¹ :=
    charAt_opposite hτ 4 s t
  apply Prod.ext
  · exact inv_inj.mp ((h₃ c d).symm.trans (hc.trans (hu.symm.trans (h₃ a b))))
  exact inv_inj.mp ((h₄ c d).symm.trans (hd.trans (hv.symm.trans (h₄ a b))))

variable [CharP F 2]

theorem two_columns (x y : H τ)
    (h₁ : x.val.val (Pi.single m4 1) m4 = y.val.val (Pi.single m4 1) m4)
    (h₂ : x.val.val (Pi.single bm4 1) bm4 = y.val.val (Pi.single bm4 1) bm4) :
    x = y := by
  obtain ⟨a,b,hx⟩ := (mem_H τ _).mp x.property
  obtain ⟨c,d,hy⟩ := (mem_H τ _).mp y.property
  rw [← hx,← hy] at h₁ h₂
  have h : a = c := Units.ext (by simpa [torus_apply,weight] using h₁)
  have k : b = d := Units.ext (by simpa [torus_apply,weight] using h₂)
  apply Subtype.ext
  apply Subtype.ext
  rw [← hx,← hy,h,k]

theorem prescribe_both (hτ : Twist τ) (u v : Fˣ) :
    ∃ g : H τ, g.val.val ∈ ⁅group τ,group τ⁆ ∧
      (∀ x y, g.val.val * swift hτ x y * g.val.val⁻¹ =
        swift hτ (u.val*x) (u.val * τ u.val * y)) ∧
      (∀ z, g.val.val * long τ z * g.val.val⁻¹ = long τ (v.val*z)) := by
  let w := u * image τ v / v
  let b := w^3 * image τ w ^ 2
  obtain ⟨hu,hv⟩ : shortChar τ (v*b) b = u ∧ (v*b)/b = v := inverse_parameters hτ u v
  refine ⟨torusEquiv τ (v*b,b),torus_mem_derived hτ _ _,?_,?_⟩
  · intro x y
    rw [torusEquiv_apply,scale_short hτ,hu]
  intro z
  rw [torusEquiv_apply,scale_long,hv]

theorem standard_card (m : ℕ) :
    let E := GaloisField 2 (2*m+1)
    Nat.card (H (iterateFrobeniusEquiv E 2 (m+1))) = (2^(2*m+1)-1)^2 := by
  dsimp only
  rw [H_card,GaloisField.card 2 (2*m+1) (by omega)]

#print axioms GI.Wilson.image_one
#print axioms GI.Wilson.image_mul
#print axioms GI.Wilson.image_inv
#print axioms GI.Wilson.image_div
#print axioms GI.Wilson.image_pow
#print axioms GI.Wilson.image_image
#print axioms GI.Wilson.weight_mul
#print axioms GI.Wilson.torus_mul
#print axioms GI.Wilson.torus_one
#print axioms GI.Wilson.torus_inv
#print axioms GI.Wilson.torus_injective
#print axioms GI.Wilson.torusHom
#print axioms GI.Wilson.torusHom_injective
#print axioms GI.Wilson.H
#print axioms GI.Wilson.mem_H
#print axioms GI.Wilson.torus_mem_H
#print axioms GI.Wilson.torusEquiv
#print axioms GI.Wilson.torusEquiv_apply
#print axioms GI.Wilson.H_abelian
#print axioms GI.Wilson.H_card
#print axioms GI.Wilson.scale_long
#print axioms GI.Wilson.scale_short
#print axioms GI.Wilson.rho_torus
#print axioms GI.Wilson.sigma_torus
#print axioms GI.Wilson.rho_H
#print axioms GI.Wilson.sigma_H
#print axioms GI.Wilson.torus_mem_derived
#print axioms GI.Wilson.Exponent.Power
#print axioms GI.Wilson.Exponent.Row
#print axioms GI.Wilson.Exponent.prod
#print axioms GI.Wilson.Exponent.prod_comm
#print axioms GI.Wilson.Exponent.act
#print axioms GI.Wilson.Exponent.act_one
#print axioms GI.Wilson.Exponent.act_twist
#print axioms GI.Wilson.Exponent.act_mul
#print axioms GI.Wilson.Exponent.act_div
#print axioms GI.Wilson.Exponent.act_add
#print axioms GI.Wilson.Exponent.act_sub
#print axioms GI.Wilson.Exponent.act_neg
#print axioms GI.Wilson.Exponent.image_zpow
#print axioms GI.Wilson.Exponent.act_prod
#print axioms GI.Wilson.Exponent.rotate
#print axioms GI.Wilson.Exponent.value
#print axioms GI.Wilson.Exponent.value_rotate
#print axioms GI.Wilson.Exponent.row
#print axioms GI.Wilson.Exponent.charAt_eq
#print axioms GI.Wilson.Exponent.det
#print axioms GI.Wilson.Exponent.norm
#print axioms GI.Wilson.Exponent.prod_conj
#print axioms GI.Wilson.Exponent.norm_det_dvd
#print axioms GI.Wilson.Exponent.eq_one_of_sq
#print axioms GI.Wilson.Exponent.eq_one_of_norm
#print axioms GI.Wilson.Exponent.det_fst
#print axioms GI.Wilson.Exponent.det_snd
#print axioms GI.Wilson.Exponent.value_div
#print axioms GI.Wilson.charAt_pair_injective
#print axioms GI.Wilson.charAt_pair
#print axioms GI.Wilson.shifted_mul
#print axioms GI.Wilson.shortChar_mul
#print axioms GI.Wilson.charAt_mul
#print axioms GI.Wilson.charAt_one
#print axioms GI.Wilson.Exponent.row_opposite
#print axioms GI.Wilson.charAt_opposite
#print axioms GI.Wilson.charAt_pair_same
#print axioms inverse_parameters
#print axioms negative_pair
#print axioms two_columns
#print axioms prescribe_both
#print axioms standard_card

end GI.Verification.WilsonTorus
