import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.Section
import Mathlib.FieldTheory.Finite.Extension

/-!
# The extension of prime degree for a single abelian section

Here the extension and the scalar-extended projective action are
constructed directly. The conclusion records the prime exponent,
the order of the quotient and the exact field size.
-/

noncomputable section

namespace GI.Vector.Coordinates.Isotropic

open Module GI.FiniteAlgebra GI.ChiefStep
open scoped TensorProduct

variable {K G U X : Type} [Field K] [Group G]
    [AddCommGroup U] [Module K U] [AddCommGroup X] [Module K X]

def extend (E : Type) [Field E] [Algebra K E] (σ : ProjectiveRight K G X) :
    ProjectiveRight E G (E ⊗[K] X) where
  act g := (σ.act g).baseChange K E X X
  act_mul g h := by
    obtain ⟨c,hc⟩ := σ.act_mul g h
    refine ⟨Units.map (algebraMap K E).toMonoidHom c, fun v => ?_⟩
    have ht : lift σ (g*h) = (c : K) • (lift σ h * lift σ g) := LinearMap.ext hc
    change (lift σ (g*h)).baseChange E v =
      (algebraMap K E c) • (lift σ h).baseChange E ((lift σ g).baseChange E v)
    rw [ht, LinearMap.baseChange_smul, LinearMap.baseChange_mul, ← algebraMap_smul E (c : K),
      LinearMap.smul_apply, mul_apply_eq_comp]

abbrev HasLines (σ : ProjectiveRight K G X) := Nonempty (LineBasis (projectiveFour σ))

variable [Finite G] [Finite K] [FiniteDimensional K X]
    {L H : Subgroup G} [L.Normal] [H.Normal]
    {ρ : LinearRight K G U} {f : End K X →ₐ[K] End K U}

theorem exact_extension (A : ChiefSection.Action ρ L H f)
    (h : ChiefStep L H) (ha : IsMulCommutative (sectionGroup L H)) :
    ∃ r : ℕ, r.Prime ∧ (∀ x : sectionGroup L H, x^r = 1) ∧
      Nat.card (sectionGroup L H) = finrank K X ^ 2 ∧
      r ∣ finrank K X ∧ r ∣ Nat.card K - 1 ∧
      ∃ (E : Type) (_f : Field E) (_h : Finite E) (_a : Algebra K E),
        finrank K E = r ∧ Nat.card E = Nat.card K ^ r ∧
        HasLines (extend E A.σ) := by
  let _ := section_normal (B := L) (U := H)
  have : Nontrivial (sectionGroup L H) :=
    (sectionGroup L H).nontrivial_iff_ne_bot.mpr h.section_minimal.nontrivial
  obtain ⟨r,hr,hp⟩ := prime_exponent h ha
  have : Fact r.Prime := ⟨hr⟩
  have B : Chief A.τ r := ⟨isMulCommutative_iff.mp ha, hp, A.faithful, A.full⟩
  have : Nontrivial X := B.nontrivial
  refine ⟨r,hr,hp,?_,B.dimension_dvd,B.divides,?_⟩
  · let _ := FiniteDimensional.fintypeBasisIndex B.basis
    rw [Nat.card_eq_fintype_card, ← finrank_eq_card_basis B.basis, finrank_linearMap, sq]
  · obtain ⟨p, hp⟩ := CharP.exists K
    let _ : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
    let _ : NeZero r := ⟨hr.ne_zero⟩
    let E := FiniteField.Extension K p r
    have hd : finrank K E = r := FiniteField.finrank_extension K p r
    refine ⟨E,inferInstance,inferInstance,inferInstance,hd,FiniteField.natCard_extension K p r,?_⟩
    refine B.lines A.σ (ChiefSection.conjugation L H) A.normalized (by rw [hd])
      (extend E A.σ) (LinearEquiv.refl E _) ?_
    exact fun g => ⟨1,fun v => (one_smul E _).symm⟩

end GI.Vector.Coordinates.Isotropic
