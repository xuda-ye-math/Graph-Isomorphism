import GITheory.Group.Height.Outer.Orthogonal.Solvable
import GITheory.Group.Height.Outer.Restricted

/-!
# Independent checks for the projective orthogonal family

The regular chart and the original projective quotient are tested
separately. The final height assertion includes the small groups,
where no assertion about the derived length is required.
-/

namespace GI.Verify.OrthogonalOuter

open GI.Orthogonal GI.Height.OuterBudget.Quad

local instance {T : Type*} [Group T] : (MulAut.conj (G := T)).range.Normal :=
  GI.Simple.inner_normal T

universe u v

variable {F Z : Type v} [Field F] [AddCommGroup Z] [Module F Z] [Finite F] [Finite Z]
    {T : Type u} [Group T] [Finite T] [IsSimpleGroup T]

omit [Finite T] [IsSimpleGroup T] in
theorem field_action {R : QuadraticForm F Z} (hr : Regular R)
    (q : Omega R →* T) (hq : Function.Surjective q)
    (hk : q.ker ≤ Subgroup.center (Omega R))
    (hsize : 16 < Nat.card F ∨ 5 ≤ Module.finrank F Z) (a : pair hr q) :
    ∃ (A : Z ≃+ Z) (σ : RingAut F) (m : F), m ≠ 0 ∧
      (∀ x, a.val (q (shift hr x)) = q (shift hr (A x))) ∧
      (∀ (c : F) (x : Z), A (c • x) = σ c • A x) ∧
      (∀ x, R (A x) = m * σ (R x)) := by
  obtain ⟨σ,m,hm,hA,hR⟩ := semilinear hr q hq hk hsize a
  exact ⟨coord hr q hk a,σ,m,hm,on_shift hr q hk a,hA,hR⟩

theorem regular (R : QuadraticForm F Z) (hR : R.polarBilin.Nondegenerate)
    (hd : 1 ≤ Module.finrank F Z) (ha : Module.finrank F Z = 2 → ∀ x, R x = 0 → x = 0)
    (hsize : 16 < Nat.card F ∨ 5 ≤ Module.finrank F Z)
    (q : (⁅group (form R),group (form R)⁆ : Subgroup (Model F Z ≃ₗ[F] Model F Z)) →* T) (hq : Function.Surjective q)
    (hk : q.ker ≤ Subgroup.center (⁅group (form R),group (form R)⁆ : Subgroup (Model F Z ≃ₗ[F] Model F Z))) :
    Subgroup.derivedSeries (MulAut T ⧸ (MulAut.conj (G := T)).range) 4 = ⊥ :=
  outer_derived ⟨hR,hd,by omega,ha⟩ q hq hk hsize

variable (Q : QuadraticForm F Z) (hQ : Q.radical = ⊥) (hn : 3 ≤ Module.finrank F Z)

theorem transported [Group.IsPerfect T] (hq : Q.radical = ⊥) (hd : 3 ≤ Module.finrank F Z)
    (e : (omegaGroup Q ⧸ Subgroup.center (omegaGroup Q)) ≃* T)
    (hs : 2^1024 < Nat.card T) :
    Subgroup.derivedSeries (MulAut T ⧸ (MulAut.conj (G := T)).range) 4 = ⊥ :=
  GI.Simple.ProjectiveOrthogonal.outer_derived_of_large
    ⟨F,Z,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,Q,hq,hd,⟨e⟩⟩ hs

include hQ hn in
theorem local_height {S : Type} [Group S] [Finite S] [IsSimpleGroup S] [Group.IsPerfect S]
    (e : (omegaGroup Q ⧸ Subgroup.center (omegaGroup Q)) ≃* S)
    (D : Subgroup (MulAut S ⧸ (MulAut.conj (G := S)).range)) :
    GI.Height.height D ^ 2 ≤ 256 * max (2^64) (Nat.log 2 (Nat.card S)) := by
  rw [← GI.Height.volume.simple S]
  have h := GI.Height.OuterBudget.Low.of_orthogonal
    ⟨F,Z,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,Q,hQ,hn,⟨e⟩⟩
  exact GI.Height.OuterBudget.low_iff.mp h D

#print axioms field_action
#print axioms anisotropic_square
#print axioms recognize
#print axioms project_index
#print axioms commutator_image_abelian
#print axioms regular
#print axioms transported
#print axioms local_height
#print axioms GI.Simple.ProjectiveOrthogonal.regular_cases
#print axioms GI.Height.OuterBudget.Low.of_orthogonal
#print axioms GI.Height.OuterBudget.Estimates.of_non_classical

end GI.Verify.OrthogonalOuter
