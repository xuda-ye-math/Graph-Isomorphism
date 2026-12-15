import GITheory.Group.Height.Outer.Geck.Weyl.RankOne

/-!
# Torus characters of all simple root groups

Each predecessor in a root string changes the character by exactly
one copy of the simple-root character. This gives the conjugation
identities simultaneously for long and short roots.
-/

namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι] [P.IsReduced] {b : P.Base} (i j : b.support) {E : Type*} [Field E]

omit [P.IsReduced] in
private theorem weight_prev (c : Eˣ) {k : ι} (hk : 0 < P.chainBotCoeff j k) :
    c.val ^ P.pairing k i =
      c.val ^ P.pairing j i * c.val ^ P.pairing (prev P j k) i := by
  have he := congrArg (P.coroot' i) (prev_spec hk)
  rw [map_add,P.root_coroot'_eq_pairing,P.root_coroot'_eq_pairing,
    P.root_coroot'_eq_pairing] at he
  rw [he,zpow_add₀ c.ne_zero]

private theorem translate_scale (c : Eˣ) (a : E) (x : Index b → E) (k : ι) :
    c.val ^ P.pairing k i * translate j a x k =
      translate j (c.val ^ P.pairing j i * a) (torus i c x) k := by
  by_cases h₀ : P.chainBotCoeff j k = 0
  · simp [translate,h₀,torus_right]
  have hp := Nat.pos_of_ne_zero h₀
  have he := weight_prev i j c hp
  by_cases h₁ : P.chainBotCoeff j (prev P j k) = 0
  · have h : P.chainBotCoeff j k = 1 := by rw [bot_prev hp,h₁]
    simp [translate,torus_right,h,he,Nat.choose]
    ring
  have hp' := Nat.pos_of_ne_zero h₁
  have he' := weight_prev i j c hp'
  by_cases h₂ : P.chainBotCoeff j (prev P j (prev P j k)) = 0
  · have h : P.chainBotCoeff j k = 2 := by rw [bot_prev hp,bot_prev hp',h₂]
    simp [translate,torus_right,h,he,he']
    ring
  have he'' := weight_prev i j c (Nat.pos_of_ne_zero h₂)
  simp only [translate,torus_right,he,he',he'']
  ring

theorem torus_positive (c : Eˣ) (a : E) :
    torus i c * positive j a = positive j (c.val ^ P.pairing j i * a) * torus i c := by
  apply LinearEquiv.ext
  intro x
  funext k
  have hd : c.val ^ P.pairing j i ≠ 0 := zpow_ne_zero _ c.ne_zero
  rw [mul_apply_eq_comp,mul_apply_eq_comp]
  cases k with
  | inl k =>
    rw [torus_left,positive_left,positive_left,torus_left,torus_right,
      P.pairing_reflectionPerm_self_left,zpow_neg]
    by_cases hk : k = j
    · simp only [hk,ite_true]
      field_simp
    · simp [hk]
  | inr k =>
    rw [torus_right]
    change _ * step j a x (.inr k) = step j _ (torus i c x) (.inr k)
    by_cases hk : k = j.val
    · subst k
      simp only [step,ite_true,torus_total,torus_right,P.pairing_reflectionPerm_self_left,zpow_neg]
      field_simp
    · simp only [step,ite_eq_right hk]
      exact translate_scale i j c a x k

theorem torus_flip (c : Eˣ) :
    torus i c * flip b E = flip b E * torus i c⁻¹ := by
  apply LinearEquiv.ext
  intro x
  funext k
  cases k with
  | inl => simp only [mul_apply_eq_comp,torus_left,flip_left]
  | inr =>
    rw [mul_apply_eq_comp,mul_apply_eq_comp,torus_right,flip_right,flip_right,
      torus_right,P.pairing_reflectionPerm_self_left,Units.val_inv_eq_inv_val,inv_zpow,
      zpow_neg,inv_inv]

theorem torus_negative (c : Eˣ) (a : E) :
    torus i c * negative j a = negative j (c.val ^ (-P.pairing j i) * a) * torus i c := by
  rw [negative,negative,← mul_assoc,← mul_assoc,torus_flip,
    mul_assoc (flip b E) (torus i c⁻¹),torus_positive,← mul_assoc,
    mul_assoc _ (torus i c⁻¹),torus_flip,inv_inv,Units.val_inv_eq_inv_val,inv_zpow,
    zpow_neg]
  simp only [mul_assoc]

end GI.Geck.Bruhat
