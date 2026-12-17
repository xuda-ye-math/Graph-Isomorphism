import GITheory.FPT.Classification

/-!
# The central-quotient notation in the finite simple group models

For a nonabelian simple target the image of the center is trivial. Thus a
surjection with central kernel is exactly an isomorphism from the full central
quotient. Neither group needs to be finite for this equivalence.
-/

namespace GI.CFSG

variable {K T : Type*} [Group K] [Group T] [IsSimpleGroup T]

/-- The isomorphism realizes the original map on every element. -/
theorem central_quotient (hn : ¬ IsMulCommutative T) (p : K →* T)
    (hp : Function.Surjective p) (hk : p.ker ≤ Subgroup.center K) :
    p.ker = Subgroup.center K ∧
      ∃ e : (K ⧸ Subgroup.center K) ≃* T, ∀ x : K, e (QuotientGroup.mk x) = p x := by
  have hc : Subgroup.center T = ⊥ :=
    (inferInstance : (Subgroup.center T).Normal).eq_bot_or_eq_top.resolve_right
      (mt Subgroup.center_eq_top_iff.mp hn)
  have he : p.ker = Subgroup.center K := by
    apply le_antisymm hk
    intro x hx
    have hx' : p x ∈ Subgroup.center T :=
      Subgroup.map_center_le_center hp ⟨x, hx, rfl⟩
    rw [hc, Subgroup.mem_bot] at hx'
    exact MonoidHom.mem_ker.mpr hx'
  refine ⟨he, (QuotientGroup.quotientMulEquivOfEq he.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective p hp), ?_⟩
  intro x
  rw [MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

theorem central_quotient_iff (hn : ¬ IsMulCommutative T) :
    (∃ p : K →* T, Function.Surjective p ∧ p.ker ≤ Subgroup.center K) ↔
      Nonempty ((K ⧸ Subgroup.center K) ≃* T) := by
  constructor
  · rintro ⟨p, hp, hk⟩
    obtain ⟨_, e, _⟩ := central_quotient hn p hp hk
    exact ⟨e⟩
  rintro ⟨e⟩
  let q := QuotientGroup.mk' (Subgroup.center K)
  refine ⟨e.toMonoidHom.comp q, e.surjective.comp (QuotientGroup.mk'_surjective _), ?_⟩
  intro x hx
  have hq : q x = 1 := e.injective ((MonoidHom.mem_ker.mp hx).trans (map_one e).symm)
  have hx' : x ∈ q.ker := MonoidHom.mem_ker.mpr hq
  rwa [show q.ker = Subgroup.center K from QuotientGroup.ker_mk' _] at hx'

end GI.CFSG
