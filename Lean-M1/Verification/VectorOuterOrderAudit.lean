import GITheory.Group.Height.Outer.Order.Vector.Classified

/-!
# Independent checks of the mixed alphabet and its price

Start from the original faithful permutation action. Reserve five
automorphism labels and test the remaining width against the precise
coefficient used by the mixed plan. Check the mixed price for arbitrary
nonnegative weight and multiplier.
-/

namespace GI.Verify.VectorOuterOrder

open GI.Simple

universe u

variable {T : Type u} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    {d : ℕ} (f : T →* Equiv.Perm (Fin d)) (hf : Function.Injective f)

include f hf in
omit [Group.IsPerfect T] in
theorem exceptional (h : ExceptionalModel T) :
    Nat.card (MulAut T) ≤ d^1140850688 := by
  rw [show 1140850688 = 17408*Scales.vectorPadBits by decide]
  exact h.vector_order ⟨f,hf⟩

include f hf in
theorem alphabet (main : ExplicitClassification.{u}) (ha : ¬ NaturalAlternating T) :
    let r := Nat.clog 2 (max d Scales.vectorPadSeed.d + 2)
    5 * Nat.clog 2 (Nat.card (MulAut T)) + 12960 * r^2 ≤ 100000 * r^2 := by
  have hw := main.vector_aut_clog (s := Scales.mk d) ⟨f,hf⟩ ha
  let r := (Scales.mk d).vectorPad.r
  change Nat.clog 2 (Nat.card (MulAut T)) ≤ 17408 * r^2 at hw
  change 5 * Nat.clog 2 (Nat.card (MulAut T)) + 12960 * r^2 ≤ 100000 * r^2
  omega

include f hf in
theorem large (main : ExplicitClassification.{u}) (ha : ¬ NaturalAlternating T)
    (hd : 65536 ≤ Nat.clog 2 (d+2)) :
    Nat.card (MulAut T) ≤ (Scales.mk d).P ^ 17408 :=
  main.vector_aut_of_bits (s := Scales.mk d) ⟨f,hf⟩ ha hd

theorem mixed (hd : 5 ≤ d) (b w : ℕ) :
    2 ^ (b * (w + max d Scales.vectorPadSeed.d)) ≤
      (Scales.mk d).F ^ (b * Scales.vectorPadFactor) * 2 ^ (b * w) := by
  rw [Nat.add_comm w, Nat.mul_add, Nat.pow_add]
  exact Nat.mul_le_mul_right _ ((Scales.mk d).vectorPad_exp hd b)

theorem single (b w d : ℕ) :
    2 ^ (b * (w + max d Scales.vectorPadSeed.d)) ≤
      2 ^ (b * Scales.vectorPadSeed.d) * 2 ^ (b * (w + d)) :=
  (Scales.mk d).vectorPad_prefactor b w

#print axioms exceptional
#print axioms alphabet
#print axioms large
#print axioms mixed
#print axioms single
#print axioms GI.Gamma.vectorPad
#print axioms GI.Scales.vectorPad_P
#print axioms GI.Scales.vectorPad_F

end GI.Verify.VectorOuterOrder
