import GIReduce.Auxiliary.SingleExponential.Central.Transversal
import GITheory.Auxiliary.SingleExponential.Central.Derived
import GITheory.Auxiliary.SingleExponential.Central.Expansion

/-!
# A field-fixed refinement in the order of the coset packet

The packet is computed once in the original group. Each entry has both
a label in the original orbit and a return in its derived stabilizer.
Any given return and destination can occur simultaneously.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central

open Normalization Equiv

namespace Positions

variable {G : Type} [Group G] [Finite G] {H : Subgroup G} {m : ℕ} (R : Packet H m)

abbrev t (i : I R) := R.tails.get i

abbrev right := RightAction.ofPerm (act R)

abbrev origin : I R := (order R).symm (QuotientGroup.mk 1)

theorem hit (g : G) (i j : I R) :
    t R i * g * (t R j)⁻¹ ∈ H ↔ (right R).act i g = j := by
  have e := destination R g⁻¹ i j
  rw [RightAction.ofPerm_act,← map_inv,eq_comm,← e]
  rw [← H.inv_mem_iff]
  simp [representative,t,mul_assoc]

def reset (i : I R) (g : G) : H := ⟨_,(hit R g i _).mpr rfl⟩

theorem reset_one (i : I R) : reset R i 1 = 1 := by
  apply Subtype.ext
  change t R i * 1 * (t R ((right R).act i 1))⁻¹ = 1
  rw [RightAction.act_one,mul_one,mul_inv_cancel]

theorem reset_mul (i : I R) (g k : G) :
    reset R i (g*k) = reset R i g * reset R ((right R).act i g) k := by
  apply Subtype.ext
  simp only [reset,Subgroup.coe_mul,RightAction.act_mul,mul_assoc,inv_mul_cancel_left]

theorem realize (i j : I R) (a : H) :
    ∃ g, (right R).act i g = j ∧ reset R i g = a := by
  let g := (t R i)⁻¹ * a.val * t R j
  have he : t R i * g * (t R j)⁻¹ = a.val := by simp [g,mul_assoc]
  have hj := (hit R g i j).mp (he.symm ▸ a.property)
  refine ⟨g,hj,Subtype.ext ?_⟩
  change t R i * g * (t R ((right R).act i g))⁻¹ = a.val
  rw [hj,he]

end Positions

namespace Prescription

open Positions

variable {F G I X : Type} [Field F] [Group G] [Finite G] [Fintype X] [DecidableEq X]
    (P : Prescription F G I) (i : I) (π : G →* Perm X) (hf : Function.Injective π)
    {m : ℕ} (D : Packet (P.derived i) m) (A : Cut.Atlas (P.labels i π))

def marking : Marking π (Positions.I D) where
  faithful := hf
  ρ := right D
  origin := origin D
  K := P.labels i π
  T := A
  c z g := P.numbered i π hf (reset D z g)
  one z := by rw [reset_one,map_one]
  mul z g k := by rw [reset_mul,map_mul]
  onto z a := by
    obtain ⟨g,hg,he⟩ := realize D (origin D) z ((P.numbered i π hf).symm a)
    exact ⟨g,hg,by rw [he,MulEquiv.apply_symm_apply]⟩

def slot (z : Positions.I D) := P.ρ.act i (t D z)

theorem slot_step (z : Positions.I D) (g : G) :
    P.ρ.act (P.slot i D z) g = P.slot i D ((right D).act z g) := by
  have h := P.fixes i (reset D z g).property
  change P.ρ.act i (t D z * g * (t D ((right D).act z g))⁻¹) = i at h
  rw [P.ρ.act_mul,P.ρ.act_eq_iff,inv_inv,P.ρ.act_mul] at h
  exact h.symm

omit [Finite G] in
theorem slot_onto (ho : ∀ j, ∃ g, P.ρ.act i g = j) : Function.Surjective (P.slot i D) := by
  intro j
  obtain ⟨g,rfl⟩ := ho j
  obtain ⟨r,hr,he⟩ := D.covers g
  obtain ⟨z,rfl⟩ := List.get_of_mem hr
  have h := P.fixes i he
  rw [P.ρ.act_mul,P.ρ.act_eq_iff,inv_inv] at h
  exact ⟨z,h⟩

def expansion (ho : ∀ j, ∃ g, P.ρ.act i g = j) : P.Expansion π (Positions.I D) where
  R := P.marking i π hf D A
  B := P.loop i π hf
  label := P.slot i D
  onto := P.slot_onto i D ho
  step := P.slot_step i D
  t := t D
  route _ := rfl
  ratio z g := congrArg Subtype.val ((P.numbered i π hf).symm_apply_apply (reset D z g))

include hf in
omit [Finite G] [DecidableEq X] in
theorem slots [Finite I] : Nat.card (Positions.I D) ≤ 2 ^ (2 * Fintype.card X) * Nat.card I := by
  rw [Nat.card_fin]
  exact D.count.trans (P.derived_width i π hf)

end Prescription
end GI.Auxiliary.SingleExponential.Central
