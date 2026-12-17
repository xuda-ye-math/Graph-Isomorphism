import GITheory.FPT.Scale
import GITheory.Abelian.Heavy.Normalizer.Classified

/-!
# Independent statements for the heavy-factor normalizer bounds

The numerical hypothesis in the general theorem is stated on full
outer groups of simple groups in faithful permutation degree.
The dual bound and the bound for normal centers do not use it.
-/

namespace GI.Verification.HeavyNormalizerAudit

open GI.Abelian.Heavy GI.Height Subgroup
open scoped GI.Linear

section Subdirect

variable {K : Type} [Group K] [Finite K] {P N : Subgroup K} [P.Normal] [N.Normal]
    {ι : Type} [Fintype ι] {H : ι → Type} [∀ i, Group (H i)]

omit [Finite K] in
theorem simultaneous (f : ∀ i, P →* H i)
    (hsep : ∀ x, (∀ i, f i x = 1) → x = 1)
    (hn : ∀ i, ((N.subgroupOf P).map (f i)).Normal)
    (U : Subgroup P)
    (hu : ∀ x ∈ U, ∀ i, f i x ∈ (N.subgroupOf P).map (f i) ⊔
      centralizer (((N.subgroupOf P).map (f i)) : Set (H i))) :
    Group.IsSolvable (((QuotientGroup.mk' (N ⊔ centralizer (N : Set K))).comp
      P.subtype).comp U.subtype).range :=
  Normalizer.solvable_kernel f hsep hn U hu

end Subdirect

section Representation

variable {K F V : Type} [Group K] [Finite K] [Field F] [Finite F] [AddCommGroup V]
    [Module F V] [Finite V] {σ : K →* (V ≃ₗ[F] V)} {c w : ℕ}
    (bound : ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T],
      ∀ d : ℕ, (∃ f : T →* Equiv.Perm (Fin d), Function.Injective f) →
        Nat.card (MulAut T ⧸ (MulAut.conj (G := T)).range) ≤ d^c)
    (hf : Function.Injective σ)
    (hi : GI.Linear.Irreducible σ) (hw : Nat.card V ≤ 2^w)

include hf hi in
omit [Finite K] in
theorem dual_and_center (N : Subgroup K) [N.Normal] :
    (Nat.card V < Nat.card N → Nat.card (centralizer (N : Set K)) < Nat.card V) ∧
    Nat.card (center N) ≤ Nat.card V :=
  ⟨Normalizer.faithful_dual hf hi N,Normalizer.normal_center hf hi N⟩

include bound in
theorem primitive (J : Subgroup (V ≃ₗ[F] V)) (hp : GI.Linear.Primitive J)
    (N : Subgroup J) [N.Normal] :
    Nat.card (J ⧸ (N ⊔ centralizer (N : Set J) : Subgroup J)) ≤ Nat.card V^(16+2*c) :=
  Normalizer.primitive bound hp N

include bound hf hi hw

theorem normalizer (N : Subgroup K) [N.Normal] :
    abelianOrder K ≤ 2^((17+2*c)*w) ∧
    mass (K ⧸ (N ⊔ centralizer (N : Set K) : Subgroup K)) ≤ (289+4*c)*w ∧
    (Nat.card V < Nat.card N → mass (K ⧸ N) ≤ (290+4*c)*w) ∧
    (Nat.card N ≤ Nat.card V → mass (K ⧸ centralizer (N : Set K)) ≤ (290+4*c)*w) := by
  have h := Normalizer.bounds bound hf hi hw
  exact ⟨Normalizer.faithful_abelian bound hf hi hw,Normalizer.faithful_outer bound hf hi hw N,
    h.large N,h.small N⟩

theorem success_or_failure :
    (mass K ≤ 3*((291+4*c)*w) ∧
      ∀ E : Subgroup K, ∀ _ : E.Normal, ¬ Accept E) ∨
    ∃ E : Subgroup K, ∃ _ : E.Characteristic, Group.IsPerfect E ∧
      (∀ N : Subgroup K, N.Normal → E ≤ N ∨ N ≤ centralizer (E : Set K)) ∧
      (2 * (mass (K ⧸ E) + mass (center E)) < mass (E ⧸ center E)) ∧
      Nat.card (center E) ≤ Nat.card V ∧
      mass (K ⧸ E) + mass (center E) ≤ (291+4*c)*w ∧
      mass (K ⧸ E) + Nat.clog 2 (Nat.card (center E)) ≤ (292+4*c)*w ∧
      (∀ D : Subgroup K, ∀ _ : D.Normal, Accept D → D = E) := by
  rcases Normalizer.alternative bound hf hi hw with h|⟨E,he,ha,hz,hm⟩
  · exact Or.inl h
  exact Or.inr ⟨E,he,ha.perfect,ha.separation,ha.strict,hz,hm,
    Normalizer.accepted_bits bound hf hi hw ha,fun _ _ h => h.unique ha⟩

end Representation

section Classified

variable {K F V : Type} [Group K] [Finite K] [Field F] [Finite F] [AddCommGroup V]
    [Module F V] [Finite V] {σ : K →* (V ≃ₗ[F] V)} {c w : ℕ}
    (main : GI.CFSG.Factors)
    (hf : Function.Injective σ)
    (hi : GI.Linear.Irreducible σ) (hw : Nat.card V ≤ 2^w)

include hf hw in
theorem bounded_dimension (hc : Module.finrank F V ≤ c) (N : Subgroup K) [N.Normal] :
    (Nat.card N ≤ Nat.card V → mass (K ⧸ centralizer (N : Set K)) ≤ c*w) ∧
    (Nat.card V < Nat.card N → mass (K ⧸ N) ≤ c*w) ∧ abelianOrder K ≤ 2^(c*w) := by
  have h := Normalizer.dimension_bounds hf hw hc
  exact ⟨h.small N,h.large N,h.abelian⟩

include hf hi hw in
theorem solvable [Group.IsSolvable K] (N : Subgroup K) [N.Normal] :
    (Nat.card N ≤ Nat.card V → mass (K ⧸ centralizer (N : Set K)) ≤ 13*w) ∧
    (Nat.card V < Nat.card N → mass (K ⧸ N) ≤ 13*w) ∧ abelianOrder K ≤ 2^(13*w) := by
  have h := Normalizer.solvable_bounds hf hi hw
  exact ⟨h.small N,h.large N,h.abelian⟩

include main in
theorem prime {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    {ρ : K →* (V ≃ₗ[ZMod p] V)} (hρ : Function.Injective ρ) (hiρ : GI.Linear.Irreducible ρ)
    (N : Subgroup K) [N.Normal] :
    let v := Module.finrank (ZMod p) V * Nat.clog 2 p
    (Nat.card N ≤ Nat.card V → mass (K ⧸ centralizer (N : Set K)) ≤ 2^37 * GI.CFSG.Scale.factor * v) ∧
    (Nat.card V < Nat.card N → mass (K ⧸ N) ≤ 2^37 * GI.CFSG.Scale.factor * v) ∧ abelianOrder K ≤ 2^(2^37 * GI.CFSG.Scale.factor * v) := by
  have h := Normalizer.classified_prime main hρ hiρ
  exact ⟨h.small N,h.large N,h.abelian⟩

include main hf hi hw

theorem classified (N : Subgroup K) [N.Normal] :
    (Nat.card N ≤ Nat.card V → mass (K ⧸ centralizer (N : Set K)) ≤ 2^37 * GI.CFSG.Scale.factor * w) ∧
    (Nat.card V < Nat.card N → mass (K ⧸ N) ≤ 2^37 * GI.CFSG.Scale.factor * w) ∧ abelianOrder K ≤ 2^(2^37 * GI.CFSG.Scale.factor * w) := by
  have h := Normalizer.classified_bounds main hf hi hw
  exact ⟨h.small N,h.large N,h.abelian⟩

theorem classified_test :
    (mass K ≤ 2^38 * GI.CFSG.Scale.factor * w ∧ ∀ E : Subgroup K, ∀ _ : E.Normal, ¬ Accept E) ∨
    ∃ E : Subgroup K, ∃ _ : E.Characteristic, Group.IsPerfect E ∧
      (∀ N : Subgroup K, N.Normal → E ≤ N ∨ N ≤ centralizer (E : Set K)) ∧
      (2 * (mass (K ⧸ E) + mass (center E)) < mass (E ⧸ center E)) ∧
      Nat.card (center E) ≤ Nat.card V ∧
      mass (K ⧸ E) + mass (center E) ≤ 2^37 * GI.CFSG.Scale.factor * w ∧
      mass (K ⧸ E) + Nat.clog 2 (Nat.card (center E)) ≤ 2^37 * GI.CFSG.Scale.factor * w ∧
      (∀ D : Subgroup K, ∀ _ : D.Normal, Accept D → D = E) := by
  rcases Normalizer.classified_alternative main hf hi hw with h|⟨E,he,ha,hz,hm,hb⟩
  · exact Or.inl h
  exact Or.inr ⟨E,he,ha.perfect,ha.separation,ha.strict,hz,hm,hb,fun _ _ h => h.unique ha⟩

end Classified

#print axioms simultaneous
#print axioms dual_and_center
#print axioms primitive
#print axioms normalizer
#print axioms success_or_failure
#print axioms Normalizer.derived_intersection
#print axioms Normalizer.mass_subdirect
#print axioms Normalizer.permutations
#print axioms Normalizer.small_residual
#print axioms Normalizer.large_lift
#print axioms Normalizer.primitive_alternative
#print axioms Normalizer.primitive_blocks
#print axioms Normalizer.irreducible_cost
#print axioms Normalizer.abelian_order
#print axioms Normalizer.abelian_normal
#print axioms Normalizer.bounds
#print axioms Normalizer.bounds_clog
#print axioms Normalizer.above
#print axioms Normalizer.rejected
#print axioms Normalizer.accepted
#print axioms Normalizer.accepted_bits
#print axioms Normalizer.alternative

#print axioms bounded_dimension
#print axioms solvable
#print axioms prime
#print axioms classified
#print axioms classified_test
#print axioms Normalizer.bounds_prime
#print axioms Normalizer.solvable_bounds
#print axioms Normalizer.dimension_bounds
#print axioms Normalizer.classified_bounds
#print axioms Normalizer.classified_prime
#print axioms Normalizer.classified_alternative

end GI.Verification.HeavyNormalizerAudit
