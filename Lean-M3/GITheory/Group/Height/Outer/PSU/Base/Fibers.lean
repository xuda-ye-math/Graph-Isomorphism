import GITheory.Group.Height.Outer.PSU.Base.Norm

/-!
# Sizes of the multiplicative fibers

The cardinality of the fixed field is the base field order. The group of
norm-one units has one more element, as does each nonzero norm fiber.
-/

namespace GI.Height.OuterBudget.Unitary

open GI.Hermitian

variable {F : Type*} [Field F] [StarRing F] {z : F}

theorem ratio_ker_card (F : Type*) [Field F] [StarRing F] :
    Nat.card (ratioUnit F).ker = Nat.card (fixed F)ˣ := by
  let u : (fixed F)ˣ → (ratioUnit F).ker := fun a =>
    ⟨Units.map (fixed F).subtype.toMonoidHom a,(mem_ratio_ker _).mpr (fixed_star a.val)⟩
  have hi : Function.Injective u := by
    intro a b h
    exact Units.ext (Subtype.ext (congrArg (fun v => (v.val : Fˣ).val) h))
  have hs : Function.Surjective u := by
    intro a
    let b : fixed F := ⟨a.val,(mem_ratio_ker _).mp a.property⟩
    have hb : b ≠ 0 := fun h => a.val.ne_zero (congrArg Subtype.val h)
    exact ⟨Units.mk0 b hb,Subtype.ext (Units.ext rfl)⟩
  exact Nat.card_congr (Equiv.ofBijective u ⟨hi,hs⟩).symm

variable [Finite F]

theorem norm_ker_card (hz : star z ≠ z) :
    Nat.card (normUnit F).ker = Nat.card (fixed F) + 1 := by
  have he := (normUnit F).ker.card_mul_index
  rw [Subgroup.index_ker,norm_range hz,ratio_ker_card] at he
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := (fixed F)ˣ))
  rw [he,Nat.card_units F,fixed_card hz,Nat.card_eq_card_units_add_one (fixed F)]
  apply Nat.sub_eq_of_eq_add
  ring

theorem norm_fiber_card (hz : star z ≠ z) (x : F) (hx : star x = x) (hn : x ≠ 0) :
    Nat.card {b : F // star b * b = x} = Nat.card (fixed F) + 1 := by
  obtain ⟨a,ha⟩ := norm_surj hz x hx
  have ha₀ : a ≠ 0 := by
    intro he
    exact hn (by rw [← ha,he,mul_zero])
  let A := Units.mk0 a ha₀
  let u : (normUnit F).ker → {b : F // star b * b = x} := fun v =>
    ⟨↑(v.val * A),by
      rw [← normUnit_apply,map_mul,MonoidHom.mem_ker.mp v.property,one_mul]
      exact ha⟩
  have hi : Function.Injective u := by
    intro v w h
    exact Subtype.ext (mul_right_cancel (show v.val * A = w.val * A from
      Units.ext (congrArg Subtype.val h)))
  have hs : Function.Surjective u := by
    intro b
    have hb : b.val ≠ 0 := by
      intro he
      exact hn (by rw [← b.property,he,mul_zero])
    let B := Units.mk0 b.val hb
    have he : normUnit F B = normUnit F A := Units.ext (b.property.trans ha.symm)
    have hm : B * A⁻¹ ∈ (normUnit F).ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
    exact ⟨⟨_,hm⟩,Subtype.ext (congrArg Units.val (inv_mul_cancel_right B A))⟩
  exact (Nat.card_congr (Equiv.ofBijective u ⟨hi,hs⟩).symm).trans (norm_ker_card hz)

theorem norm_one_card (hz : star z ≠ z) :
    Nat.card {b : F // star b * b = 1} = Nat.card (fixed F) + 1 :=
  norm_fiber_card hz 1 (star_one F) one_ne_zero

end GI.Height.OuterBudget.Unitary
