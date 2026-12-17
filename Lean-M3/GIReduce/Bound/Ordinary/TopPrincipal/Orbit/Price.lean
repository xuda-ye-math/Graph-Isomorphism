import GIReduce.Bound.Ordinary.TopPrincipal.Orbit.Trivial
import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.Stabilizer

/-!
# A polynomial charge for the projective branch

The truncation cap may be any specified monomial in the ordinary
scale and the internal measure. This permits a bound exponential
in the degree times a polynomial in the module dimension.
-/

namespace GI.Faithful.Ordinary.TopPrincipal.Projected

open GI.Bound GI.Tables GI.Vector.Affine.Frame.Projected

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {cap S : ℕ}

theorem basic (ha : 2 ≤ S) (hc : cap ≤ S) (hn : Fintype.card P ≤ S)
    (hg : N.gens.length ≤ S) (hm : N.dimension ≤ S) : allowance N cap ≤ S^61 := by
  have e := Size.one ((by decide : 1 ≤ 2).trans ha)
  have c := Size.one hc
  have w := Size.mul c (Size.plus ha e (Size.mul (Size.one ha) (Size.one hg)))
  have t := Size.mul c (Size.plus ha w (Size.mul w w))
  have r := Size.plus ha (Size.plus ha c (Size.mul w (Size.plus ha c e)))
    (Size.plus ha (Nat.pow_le_pow_left hn 2) e)
  have z := Nat.pow_le_pow_left (Size.add ha (Size.one hm) e) 30
  rw [← pow_mul] at z
  exact Size.plus ha (Size.plus ha t r) z

def price (u : Monomial) := Perfect.raise (u.plus ⟨0,13*12⟩) 61

variable {j : Internal d} {hd : 5 ≤ d} (hz : N.Bounds (j.single hd).measure)
    (hm : N.dimension ≤ j.measure^2) (u : Monomial)

include hz hm in
theorem price_le :
    allowance N (u.eval (Scales.mk d).F j.measure) ≤ (price u).eval (Scales.mk d).F j.measure := by
  have h₂ := (by decide : 2 ≤ 16).trans j.min_measure
  have e := Monomial.plus_eval u ⟨0,13*12⟩ (Scales.mk d).F_pos h₂
  have hc := (Nat.le_add_right _ _).trans e
  have he := (Nat.le_add_left _ _).trans e
  rw [show (Monomial.mk 0 (13*12)).eval (Scales.mk d).F j.measure = j.measure^(13*12)
    by rw [Monomial.eval,pow_zero,one_mul]] at he
  have ng := hz.gens.trans ((Nat.pow_le_pow_left (j.single_size hd) 12).trans_eq
    (pow_mul _ 13 12).symm)
  have np := hz.degree.trans ((Nat.pow_le_pow_left (j.single_size hd) 6).trans_eq
    (pow_mul _ 13 6).symm)
  rw [price,Perfect.raise_eval]
  apply basic ((Size.up h₂ (Size.one h₂) (by decide : 1 ≤ 13*12)).trans he) hc
    _ (ng.trans he) ((Size.up h₂ hm (by decide)).trans he)
  exact (Size.up h₂ np (by decide)).trans he

end GI.Faithful.Ordinary.TopPrincipal.Projected
