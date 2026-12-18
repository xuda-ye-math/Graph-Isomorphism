import GITheory.Group.Height.Outer.PSU.RankAction.Kernel

/-!
# Independent checks for the unitary rank-one action

The coefficient formula is checked with explicit elementary matrices.
The unitary check uses an arbitrary subgroup preserving both root groups,
so it does not require a particular choice of stabilizer.
-/

namespace GI.Verify.UnitaryAction

open Matrix GI.Height.OuterBudget GI.Height.OuterBudget.Unitary
open scoped MatrixGroups

variable {T : Type*} [Group T]

section Coefficients

variable {k : Type*} [Field k] [Finite k]
private theorem ij : (0 : Fin 2) ≠ 1 := by decide
local notation "u" => SpecialLinearGroup.transvection ij (F := k)
local notation "l" => SpecialLinearGroup.transvection ij.symm (F := k)

theorem coefficients (p : SL(2,k) →* T) (hp : p.ker ≤ Subgroup.center SL(2,k))
    (A : Subgroup (MulAut T))
    (hu : ∀ a : A, ∀ x : k, ∃ y : k, a.val (p (u x)) = p (u y))
    (hl : ∀ a : A, ∀ x : k, ∃ y : k, a.val (p (l x)) = p (l y)) :
    ∃ σ : A →* RingAut k, ∀ a : A, ∃ c : k, c ≠ 0 ∧ ∀ x : k,
      a.val (p (u x)) = p (u (σ a x * c)) ∧ a.val (p (l x)) = p (l (σ a x / c)) := by
  obtain ⟨f,hf⟩ := RankAction.coefficient_action p hp A hu hl
  refine ⟨(RankTwo.fieldMap k).comp f,fun a =>
    ⟨RankTwo.first (f a) 1,RankTwo.first_one_ne _,fun x => ?_⟩⟩
  have he : RankTwo.second (f a) x = RankTwo.normalized (f a) x / RankTwo.first (f a) 1 := by
    apply (eq_div_iff (RankTwo.first_one_ne _)).mpr
    apply mul_right_cancel₀ (RankTwo.first_one_ne (f a))
    rw [← RankTwo.first_normalized,RankTwo.first_second (f a) x]
    ring
  have h := hf a x
  rw [RankTwo.first_normalized (f a) x,he] at h
  exact h

end Coefficients

theorem unitary {F ι : Type*} [Field F] [StarRing F] [Finite F] [Fintype ι]
    (q : SU ι F →* T) (hk : q.ker ≤ Subgroup.center (SU ι F))
    (δ : F) (hd : δ ≠ 0) (hs : star δ = -δ)
    (A : Subgroup (MulAut T))
    (h : ∀ b ∈ A, (root q).map b.toMonoidHom = root q ∧
      ((root q).map (MulAut.conj (q (weyl ι δ hd hs))).toMonoidHom).map b.toMonoidHom =
        (root q).map (MulAut.conj (q (weyl ι δ hd hs))).toMonoidHom)
    (a : A) (ha : a ∈ Subgroup.derivedSeries A 2) :
    (∀ z h, a.val (q (shift 0 z h)) = q (shift 0 z h)) ∧
    a.val (q (weyl ι δ hd hs)) = q (weyl ι δ hd hs) ∧
    (∀ t ht hts, a.val (q (torus ι t ht hts)) = q (torus ι t ht hts)) := by
  have hA : A ≤ pair q δ hd hs := fun b hb => (mem_pair q δ hd hs b).mpr (h b hb)
  let i := Subgroup.inclusion hA
  exact pair_derived q hk δ hd hs (i a) (Subgroup.map_derivedSeries_le_derivedSeries i 2 ⟨a,ha,rfl⟩)

theorem root_fixer {F ι : Type*} [Field F] [StarRing F] [Finite F] [Fintype ι]
    (q : SU ι F →* T) (hk : q.ker ≤ Subgroup.center (SU ι F))
    (δ : F) (hd : δ ≠ 0) (hs : star δ = -δ)
    (a : MulAut T) (hr : ∀ z h, a (q (shift 0 z h)) = q (shift 0 z h))
    (ho : ((root q).map (MulAut.conj (q (weyl ι δ hd hs))).toMonoidHom).map a.toMonoidHom =
      (root q).map (MulAut.conj (q (weyl ι δ hd hs))).toMonoidHom) :
    a (q (weyl ι δ hd hs)) = q (weyl ι δ hd hs) ∧
    (∀ t ht hts, a (q (torus ι t ht hts)) = q (torus ι t ht hts)) := by
  have hfix : ∀ u ∈ root q, a u = u := by
    rintro _ ⟨z,h,rfl⟩
    exact hr z h
  have hm : (root q).map a.toMonoidHom = root q := by
    ext u
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact (hfix v hv).symm ▸ hv
    intro hu
    exact ⟨u,hu,hfix u hu⟩
  exact pair_fixes_of_root q hk δ hd hs ⟨a,(mem_pair q δ hd hs a).mpr ⟨hm,ho⟩⟩ hfix

#print axioms coefficients
#print axioms unitary
#print axioms root_fixer
#print axioms RankAction.kernel_iff
#print axioms pair_coefficient_kernel
#print axioms pair_fixes_of_root
#print axioms RankAction.descend
#print axioms RankAction.coefficient_action
#print axioms RankAction.derived_fixed
#print axioms RankAction.plane_injective
#print axioms RankAction.central_kernel
#print axioms RankAction.root_iff
#print axioms RankAction.opposite_iff
#print axioms RankAction.weyl_mem
#print axioms RankAction.torus_mem
#print axioms pair_derived_range
#print axioms pair_derived

end GI.Verify.UnitaryAction
