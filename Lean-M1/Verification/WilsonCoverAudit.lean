import GITheory.Group.Height.Outer.Wilson.Cover.Standard

/-!
# Checks for the large Ree cover

The center and the surjective map are tested with their hypotheses
unpacked. The height transfer is checked with a separate bound for
every subgroup of the outer automorphism group.
-/

namespace GI.Verification.WilsonCoverAudit

open Wilson Height Height.OuterBudget

variable {F T : Type} [Field F] [CharP F 2] [Finite F] [Group T] {τ : F ≃+* F}

theorem isomorphism (hτ : Twist τ) (hq : 4 ≤ Nat.card F)
    (hn : Subgroup.normalizer (positive hτ : Set (group τ)) = positive hτ ⊔ H τ)
    (hf : ∀ u ∈ positive hτ, (∀ t ∈ H τ, t*u = u*t) → u = 1)
    (K : Subgroup (Ambient F)) (hd : ⁅group τ,group τ⁆ ≤ K) (hk : K ≤ group τ)
    (p : K →* T) (hp : Function.Surjective p) (hc : p.ker ≤ Subgroup.center K) :
    K = group τ ∧ Nonempty (group τ ≃* T) := by
  refine ⟨?_,cover_equiv hτ hq (center_eq_bot hτ hn hf) hd hk p hp hc⟩
  rw [perfect hτ hq] at hd
  exact le_antisymm hk hd

set_option exponentiation.threshold 1024 in
omit [CharP F 2] in
theorem smallest [Finite T] (hq : Nat.card F = 2) (K : Subgroup (Ambient F))
    (p : K →* T) (hp : Function.Surjective p) : Low T := by
  have hs := Wilson.order p hp
  rw [hq] at hs
  exact Low.of_small (hs.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by decide : 676 ≤ 1024)))

theorem transfer [Finite T] (h : Simple.LargeRee.{0,0} T)
    (hmain : ∀ (F : Type) [Field F] [CharP F 2] [Finite F] {τ : F ≃+* F}
      (hτ : Twist τ), 4 ≤ Nat.card F →
      letI := Wilson.finite (group τ)
      Subgroup.normalizer (positive hτ : Set (group τ)) = positive hτ ⊔ H τ ∧
      (∀ u ∈ positive hτ, (∀ t ∈ H τ, t*u = u*t) → u = 1) ∧ Low (group τ)) :
    ∃ e : ℕ, e^2 ≤ 256 * max (2^64) (volume T) ∧
      ∀ U : Subgroup (Simple.Outer T), height U ≤ e := by
  have hl : Low T := by
    apply h.low_of_standard
    intro F _ _ _ τ hτ hq
    obtain ⟨hn,hf,hg⟩ := hmain F hτ hq
    exact ⟨center_eq_bot hτ hn hf,hg⟩
  obtain ⟨e,he,hu⟩ := hl
  exact ⟨e,he,fun U => height.le_iff.mpr (hu U)⟩

#print axioms center_le_H
#print axioms central_torus
#print axioms Wilson.center_eq_bot
#print axioms Wilson.perfect
#print axioms cover_equiv
#print axioms Simple.LargeRee.low_of_standard
#print axioms isomorphism
#print axioms smallest
#print axioms transfer

end GI.Verification.WilsonCoverAudit
