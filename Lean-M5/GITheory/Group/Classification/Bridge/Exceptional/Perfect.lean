import GITheory.Group.Classical.Derived
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# A perfect image survives a central quotient

A nontrivial perfect image lies in the derived group and cannot be central
there. This gives a rank-one map in the required quotient without proving
that the entire fixed group is perfect or that its center is trivial.
-/

namespace GI.Simple.ExceptionalBridge

open scoped MatrixGroups

variable {A G T : Type*} [Group A] [Group G] [Group T]

theorem range_perfect [Group.IsPerfect A] (ρ : A →* G) : ⁅ρ.range, ρ.range⁆ = ρ.range := by
  rw [← map_commutator_eq, Group.IsPerfect.commutator_eq_top, Subgroup.map_top]

/-- Even a proper central kernel cannot kill a nontrivial perfect image. -/
theorem comp_ne_one [Group.IsPerfect A] (p : G →* T) (hp : p.ker ≤ Subgroup.center G)
    (ρ : A →* G) (hρ : ρ ≠ 1) : p.comp ρ ≠ 1 := by
  intro h
  have hc : ρ.range ≤ Subgroup.center G := by
    rintro _ ⟨x, rfl⟩
    exact hp (show ρ x ∈ p.ker from DFunLike.congr_fun h x)
  apply hρ
  rw [← MonoidHom.range_eq_bot_iff, ← range_perfect ρ]
  exact bot_unique ((Subgroup.commutator_mono hc hc).trans
    (Subgroup.commutator_center_left _).le)

/-- The subgroup `H` is allowed to be an arbitrary ambient realization of
a fixed group. No perfectness hypothesis on `H` enters the construction. -/
theorem through_derived [Group.IsPerfect A] {H : Subgroup G}
    (e : T ≃* ↥⁅H, H⁆ ⧸ Subgroup.center ↥⁅H, H⁆)
    (ρ : A →* G) (hm : ∀ g, ρ g ∈ H) (hρ : ρ ≠ 1) :
    ∃ ψ : A →* T, ψ ≠ 1 := by
  have hr : ρ.range ≤ H := by rintro _ ⟨x, rfl⟩; exact hm x
  have hd : ρ.range ≤ ⁅H, H⁆ := by
    rw [← range_perfect ρ]
    exact Subgroup.commutator_mono hr hr
  let f := ρ.codRestrict ⁅H, H⁆ (fun g => hd ⟨g, rfl⟩)
  have hf : f ≠ 1 := by
    intro h
    apply hρ
    ext x
    exact congrArg Subtype.val (DFunLike.congr_fun h x)
  let p := e.symm.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center ↥⁅H, H⁆))
  have hp : p.ker = Subgroup.center ↥⁅H, H⁆ :=
    (MonoidHom.ker_comp_of_injective _ _ e.symm.injective).trans (QuotientGroup.ker_mk' _)
  exact ⟨p.comp f, comp_ne_one p hp.le f hf⟩

/-- At least four field elements suffice for perfection of the source. -/
theorem linear_through_derived {K : Type*} [Field K] [Finite K] (hk : 4 ≤ Nat.card K)
    {H : Subgroup G} (e : T ≃* ↥⁅H, H⁆ ⧸ Subgroup.center ↥⁅H, H⁆)
    (ρ : SL(2,K) →* G) (hm : ∀ g, ρ g ∈ H) (hρ : ρ ≠ 1) :
    ∃ ψ : SL(2,K) →* T, ψ ≠ 1 := by
  let : Group.IsPerfect SL(2,K) := LinearRoot.perfect (Or.inr hk)
  exact through_derived e ρ hm hρ

end GI.Simple.ExceptionalBridge
