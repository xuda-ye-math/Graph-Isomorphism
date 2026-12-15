import GIReduce.Algebra.Finite.UnitLift

/-!
# Unit representatives for additive cosets of right ideals

The normal-form projection need only be linear. It does not impose any
two-sidedness condition on the ideal. One linear equation detects whether
the coset contains a unit, and the correction preserves the coset.
-/

noncomputable section

namespace GI.FiniteAlgebra

open Module MulOpposite

variable {F A : Type*} [Field F] [DecidableEq F] [Ring A] [Algebra F A]
  {p k n : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (d : Basis (Fin k) (ZMod p) F)
  (b : Basis (Fin n) F A) (xs : List A) (a : A)

def rightUnit : Option Aˣ :=
  let c := Coordinates.fromBasis b
  let q := reduceRows xs c.tests
  (c.solve c (q.comp (LinearMap.mulLeft F a)) (q 1)).map (correctUnit d b a)

theorem rightUnit_correct (J : Submodule Aᵐᵒᵖ A) (hs : ∀ x, x ∈ rowSpan F xs ↔ x ∈ J) :
    match rightUnit d b xs a with
    | none => ¬∃ u : Aˣ, u.val - a ∈ J
    | some u => u.val - a ∈ J := by
  let c := Coordinates.fromBasis b
  let q := reduceRows xs c.tests
  have hq (x : A) : q x = 0 ↔ x ∈ J := by
    rw [← hs]
    constructor
    · intro hx
      have h := sub_reduceRows xs c.tests x
      change x - q x ∈ rowSpan F xs at h
      rwa [hx, sub_zero] at h
    · exact fun hx => reduceRows_zero xs c.tests (fun z _ => c.separates z) hx
  have hm (x : A) (hx : x ∈ J) (y : A) : x*y ∈ J := J.smul_mem (op y) hx
  cases h : rightUnit d b xs a with
  | none =>
    rintro ⟨u,hu⟩
    have h₁ := (hq _).mpr (hm _ hu (↑u⁻¹ : A))
    rw [sub_mul, Units.mul_inv, map_sub, sub_eq_zero] at h₁
    exact c.solve_none c (q.comp (LinearMap.mulLeft F a)) (q 1)
      (Option.map_eq_none_iff.mp h) (↑u⁻¹ : A) h₁.symm
  | some u =>
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h
    have he : q (a*x) = q 1 := c.solve_some c (q.comp (LinearMap.mulLeft F a)) (q 1) hx
    change (correctUnit d b a x).val - a ∈ J
    rw [correctUnit_val, corrected, add_sub_cancel_left]
    exact hm _ ((hq _).mp (by rw [map_sub, he, sub_self])) _

end GI.FiniteAlgebra
