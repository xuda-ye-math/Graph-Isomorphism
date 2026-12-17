import GITheory.Group.Classification.Bridge.Exceptional.Models
import GITheory.Group.Classification.Bridge.Geck.Cartan
import CFSG.Blueprint.Catalog

/-!
# The seven Chevalley alternatives of the catalogue

All comparisons are made over the field supplied by the catalogue. The
fixed subgroup is transferred to the standard extension only at the last
step. The split alternative never requires a diagram automorphism.
-/

namespace GI.Simple.GeckBridge

open _root_.CFSG.Blueprint _root_.CFSG.Blueprint.Chevalley
open _root_.CFSG.Assembly.LowTwoRank

variable {T : Type} [Group T] {p f : ℕ}

variable
  (equiv : ∀ (τ : Tag) (K : Type) [Field K], adjointGroup τ K ≃* Geck.group (base τ) K)
  (diagram : ∀ t : TwistTag, Geck.Diagram (base t.tag))
  (intertwine : ∀ (t : TwistTag) {K : Type} [Field K] [Finite K] (β : K ≃+* K)
    (x : adjointGroup t.tag K),
    twistHom t K β.toRingHom x.val =
      ((equiv t.tag K).symm ((diagram t).twist β (equiv t.tag K x))).val)

include equiv in
theorem of_untwisted {τ : Tag} {q : ℕ} (ht : τ ≠ .D4) (h : UntwistedChevalleyModel T τ q) :
    SplitExceptional.{0,0} T := by
  obtain ⟨K, _, _, _, h⟩ := h
  exact ExceptionalBridge.split (split τ ht) (equiv τ K) h

include equiv diagram intertwine in
theorem of_twisted {t : TwistTag} [Fact p.Prime] (hf : 1 ≤ f)
    (h : TwistedChevalleyModel T t (p ^ f)) : DiagramExceptional.{0,0} T := by
  obtain ⟨K, _, _, hc, σ, hσ, h⟩ := h
  let β := RingEquiv.ofBijective σ (Finite.injective_iff_bijective.mp σ.injective)
  exact ExceptionalBridge.diagram (diagram t) hf (twisted t) hc (twistHom t K σ) β hσ
    (equiv t.tag K) (intertwine t β) h

include equiv diagram intertwine in
theorem of_chevalley {t : StatedLieTag} (h : ChevalleyExceptionalModel T t p f) :
    SplitExceptional.{0,0} T ∨ DiagramExceptional.{0,0} T := by
  obtain ⟨⟨hp, hf, _⟩, h⟩ := h
  let : Fact p.Prime := ⟨hp⟩
  cases t with
  | G2 => exact Or.inl (of_untwisted equiv (τ := .G2) (by decide) h)
  | F4 => exact Or.inl (of_untwisted equiv (τ := .F4) (by decide) h)
  | E6 => exact Or.inl (of_untwisted equiv (τ := .E6) (by decide) h)
  | E7 => exact Or.inl (of_untwisted equiv (τ := .E7) (by decide) h)
  | E8 => exact Or.inl (of_untwisted equiv (τ := .E8) (by decide) h)
  | twistedE6 => exact Or.inr (of_twisted equiv diagram intertwine (t := .E6) (p := p) hf h)
  | trialityD4 => exact Or.inr (of_twisted equiv diagram intertwine (t := .D4) (p := p) hf h)
  | _ => exact h.elim

end GI.Simple.GeckBridge
