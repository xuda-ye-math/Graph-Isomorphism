import GIReduce.Bound.Ordinary.TopPrincipal.Orbit.Packet
import GIReduce.Bound.Ordinary.TopPrincipal.Orbit.Price

/-!
# Monomial for the short packet branch

A user-supplied threshold can be increased to include every
restricted frame of dimension at most the prescribed degree power.
The work measure counts ordinary requests and the affine charge.
-/

namespace GI.Faithful.Ordinary.TopPrincipal.Projected

open GI.Bound GI.Vector.Affine.Frame.Projected GI.Vector.Affine.Price

variable {p d a k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    {j : Internal d} (hd : 5 ≤ d) (hm : N.dimension ≤ j.measure^2)

def threshold (v : Monomial) (a k : ℕ) := v.plus ⟨indexPower a k,0⟩

def slotPrice (v : Monomial) (k : ℕ) :=
  let one : Monomial := ⟨0,0⟩
  let ordinary := v.product ((Monomial.mk (letterPower k) 0).plus one)
  let scalar := Perfect.raise ((Monomial.mk 0 2).plus one) 30
  (ordinary.plus scalar).plus one

theorem threshold_le (v : Monomial) (j : Internal d) :
    (Scales.mk d).F ^ indexPower a k ≤ (threshold v a k).eval (Scales.mk d).F j.measure := by
  have h := Monomial.plus_eval v ⟨indexPower a k,0⟩ (Scales.mk d).F_pos
    ((by decide : 2 ≤ 16).trans j.min_measure)
  have e := (Nat.le_add_left _ _).trans h
  rw [show (Monomial.mk (indexPower a k) 0).eval (Scales.mk d).F j.measure =
    (Scales.mk d).F ^ indexPower a k by rw [Monomial.eval,pow_zero,mul_one]] at e
  exact e

include hd hm in
theorem slot_le (v : Monomial) (k : ℕ) :
    slotFee (v.eval (Scales.mk d).F j.measure) k N ≤
      (slotPrice v k).eval (Scales.mk d).F j.measure := by
  have h₁ := (Scales.mk d).F_pos
  have h₂ := (by decide : 2 ≤ 16).trans j.min_measure
  have e : 1 ≤ (Monomial.mk 0 0).eval (Scales.mk d).F j.measure := by simp [Monomial.eval]
  apply le_trans _ (Monomial.plus_eval _ _ h₁ h₂)
  apply Nat.add_le_add _ e
  apply le_trans _ (Monomial.plus_eval _ _ h₁ h₂)
  rw [Monomial.product_eval,Perfect.raise_eval]
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_left
    apply le_trans _ (Monomial.plus_eval _ _ h₁ h₂)
    apply Nat.add_le_add _ e
    rw [Monomial.eval,pow_zero,mul_one]
    exact letters ((by decide : 1 ≤ 5).trans hd)
  apply Nat.pow_le_pow_left
  apply le_trans _ (Monomial.plus_eval _ _ h₁ h₂)
  apply Nat.add_le_add _ e
  rwa [Monomial.eval,pow_zero,one_mul]

end GI.Faithful.Ordinary.TopPrincipal.Projected
