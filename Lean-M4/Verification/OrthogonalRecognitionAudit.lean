import GITheory.Group.Height.Outer.Orthogonal.Recognize.Final

/-!
# Independent checks of orthogonal translation recognition

Expand the split-space alternatives using the shear displacement.
The quotient result states all regularity assumptions on the
complement explicitly and compares actual images of translations.
-/

namespace GI.Verification.OrthogonalRecognitionAudit

open GI.Orthogonal GI.Height.OuterBudget.Quad QuadraticMap

variable {F V Z T : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup Z] [Module F Z] [Group T]

theorem incidence (Q : QuadraticForm F V) (D : Fin 3 → Submodule F V)
    (hs : ∀ i, ∀ x ∈ D i, Q x = 0)
    (hf : ∀ i x, (∀ y ∈ D i, polar Q x y = 0) → x ∈ D i)
    (hl : ∀ i j, ∀ u ∈ D i, ∀ v ∈ D i, ∀ x ∈ D j,
      polar Q x u • v - polar Q x v • u ∈ D j) : ¬ Function.Injective D := by
  intro hi
  have h (i : Fin 3) : Recognize.Full Q (D i) := ⟨hs i,hf i⟩
  have he := Recognize.full_unique (h 0) (h 1) (h 2) (hl 0 1) (hl 0 2) (hl 1 2)
    (hl 2 1) (hi.ne (by decide)) (hi.ne (by decide))
  exact (by decide : (1 : Fin 3) ≠ 2) (hi he)

variable [Finite F] [Finite Z] {R : QuadraticForm F Z}

theorem recognize_chart (nd : R.polarBilin.Nondegenerate)
    (hn : 1 ≤ Module.finrank F Z) (hs : 3 ≤ Nat.card F ∨ 5 ≤ Module.finrank F Z)
    (ht : Module.finrank F Z = 2 → ∀ v, R v = 0 → v = 0)
    (q : Omega R →* T) (hq : Function.Surjective q)
    (hk : ∀ g : Omega R, q g = 1 → ∀ k : Omega R, k*g = g*k) :
    ∃ U : Subgroup (MulAut T), Nat.card (MulAut T ⧸ U) ≤ 3 ∧
      ∀ a ∈ U, ∃ t : T, ∀ y : T,
        (∃ g : Omega R, (∃ x : Z, g.val = shear R x 1) ∧ a (q g) = y) ↔
        (∃ g : Omega R, (∃ x : Z, g.val = shear R x 1) ∧ t * q g * t⁻¹ = y) := by
  have hr : Regular R := ⟨nd,hn,hs,ht⟩
  obtain ⟨U,hu,he⟩ := recognize hr q hq (fun g hg => Subgroup.mem_center_iff.mpr (hk g hg))
  refine ⟨U,hu,fun a ha => ?_⟩
  obtain ⟨t,ht'⟩ := he a ha
  refine ⟨t,fun y => ?_⟩
  have hm (b : MulAut T) :
      (∃ g : Omega R, (∃ x : Z, g.val = shear R x 1) ∧ b (q g) = y) ↔
      y ∈ (translations hr q).map b.toMonoidHom := by
    constructor
    · rintro ⟨g,⟨x,hx⟩,hg⟩
      exact ⟨q g,⟨x,congrArg q (Subtype.ext hx.symm)⟩,hg⟩
    rintro ⟨_,⟨x,rfl⟩,hb⟩
    exact ⟨shift hr x,⟨x,rfl⟩,hb⟩
  exact (hm a).trans ((iff_of_eq (congrArg (fun L : Subgroup T => y ∈ L) ht')).trans
    (hm (MulAut.conj t)).symm)

#print axioms Recognize.full_unique
#print axioms Recognize.flag_pgroup
#print axioms Recognize.Stable.normalizes
#print axioms Recognize.axis_normalizes
#print axioms Recognize.sylow_axis
#print axioms Recognize.exists_slide
#print axioms Recognize.Slide.commute
#print axioms Recognize.line_or_full
#print axioms Recognize.dichotomy
#print axioms axis_max
#print axioms Sylows.transfer
#print axioms Recognize.alternatives
#print axioms Recognize.at_most_three
#print axioms GI.Height.OuterBudget.Quad.recognize
#print axioms incidence
#print axioms recognize_chart

end GI.Verification.OrthogonalRecognitionAudit
