import GITheory.FPT.Classification
import GITheory.FPT.Local
import GITheory.Group.Height.Alignment.Absence

/-!
# Independent checks of the alternating alignment budget

Spell out support by pointwise membership and demands on the original
simple coordinates. The proper projection and common projection checks
both start with the row hypotheses, without an assumed support product.
-/

namespace GI.Verify.AlignmentBudget

open GI.Height GI.Height.Alignment Subgroup

variable (main : GI.CFSG) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    {t s o j : ℕ} (ht : 5 ≤ t) (hII : ¬ GI.Height.Alternating.TypeI t)

include main estimates ht hII

theorem missing (U : Subgroup (Equiv.Perm (Fin t)))
    (h : ∀ v : Finset (Fin t), 2^20*t < 2^20*v.card + t →
      ¬ ∀ g : alternatingGroup (Fin t), g.val.supportFinset ⊆ v → g.val ∈ U) :
    height U < GI.Height.Alternating.price t := by
  apply proper_alt main estimates ht hII U (Nat.card_fin _).le
  intro v hv hn
  exact h v hv fun g hg => hn ⟨g,GI.Alternating.mem_onLetters.mpr hg,rfl⟩

variable {P H T I : Type} [Group P] [Finite P] [Group H] [Finite H]
    [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] [Finite I]
    {A F : Subgroup P} [F.Normal] {p : I → F →* T} (e : T ≃* alternatingGroup (Fin t))
    (r : Proper.Row p) (hc : centralizer (F : Set P) = ⊥) (hu : At j (P ⧸ F))
    (hp : ∀ i, Paid (j+1) (p i)) (hn : Nontrivial A) (hj : j+1 ≤ height H)
    (hm : mass P ≤ mass H)

include e r hc hu hp hn hj hm

theorem surviving_supplement (ha : A ⊔ F = ⊤) (hbad : potential H < potential A + 1/32) :
    ∃ (s : ℕ) (u : I → Finset (Fin t)),
      2^20*t < 2^20*s + t ∧ s ≤ t ∧ ¬ GI.Height.Alternating.TypeI s ∧
      GI.Height.Alternating.price s = GI.Height.Alternating.price t ∧
      (∀ i, (u i).card = s) ∧
      (∀ v : I → T, (∀ i, (e (v i)).val.supportFinset ⊆ u i) →
        ∃ x : F, x.val ∈ A ∧ ∀ i, p i x = v i) ∧
      (∀ i (v : Finset (Fin t)), 2^10*t < 2^10*v.card + t →
        (∀ g : alternatingGroup (Fin t), g.val.supportFinset ⊆ v →
          ∃ x : F, x.val ∈ A ∧ e (p i x) = g) → v ⊆ u i) ∧
      height (A ⧸ residual j A) ≤ j ∧
      mass (A ⧸ residual j A) ≤ Nat.card I * (256 * (t-s) + 257) ∧
      height A = height (A ⧸ centralizer (residual j A : Set A)) ∧
      524288 * mass A ≤ 524289 * mass (A ⧸ centralizer (residual j A : Set A)) := by
  obtain ⟨hw,s,u,b⟩ := (alternative main estimates ht hII e r (r.supplement ha) hc hu hp
    hn hj hm).resolve_left hbad.not_ge
  obtain ⟨hh,hq⟩ := b.residual_bound ht hII
  refine ⟨s,u,b.survives.large,b.survives.le,b.survives.late,b.survives.price,b.card,
    ?_,?_,hh,hq,b.full_height,b.ratio ht hII⟩
  · intro v hv
    obtain ⟨w,hw'⟩ := b.realize v (fun i => GI.Alternating.mem_onLetters.mpr (hv i))
    exact ⟨restrict A.subtype hw w,w.val.property,hw'⟩
  intro i v hv hg
  have hl := GI.Height.Alternating.large ht hII
  apply b.toSupports.maximal (by omega) i v hv
  intro g h
  obtain ⟨x,hx,he⟩ := hg g (GI.Alternating.mem_onLetters.mp h)
  exact ⟨⟨⟨x.val,hx⟩,x.property⟩,he⟩

theorem common_child {Φ : ℝ} (hΦ : potential H ≤ Φ)
    (ha : ∀ i k, ∃ a : A, ∀ x : F, p k (MulAut.conjNormal a.val x) = 1 ↔ p i x = 1)
    (hd : Nat.card I ≤ o) (ho : o * GI.Height.Alternating.massAt t ≤ mass H)
    (hbad : Φ < potential A + 1/2^15) :
    2047 * o < 2048 * Nat.card I ∧
    (Nontrivial (A ⧸ residual j A) → potential (A ⧸ residual j A) + 1 ≤ Φ) ∧
    ∀ {G L : Type} [Group G] [Group L] [Finite L] (f : G →* A), Function.Surjective f →
      ∀ g : G →* L, mass g.range ≤ (o-Nat.card I) * (GI.Height.Alternating.massAt t + 257) →
        ∀ w : residual j A, ∃ x : G, g x = 1 ∧ f x = w.val := by
  obtain ⟨_,_,_,b⟩ := (common main estimates ht hII e r ha hc hu hp hn hj hm hΦ hd ho).resolve_left
    hbad.not_ge
  exact ⟨b.majority,b.quotient,fun f hf g hg =>
    b.toIndependent.pure ht hII b.fraction f hf g hg⟩

#check GI.Height.Alignment.supplement
#check GI.Height.Alignment.common
#print axioms missing
#print axioms surviving_supplement
#print axioms common_child
#print axioms GI.Height.Alignment.proper_alt
#print axioms GI.Height.Alignment.absence
#print axioms GI.Height.Alignment.failed_test
#print axioms GI.Height.Alignment.missing_assignment
#print axioms GI.Height.Alignment.Independent.membership
#print axioms GI.Height.Alignment.alternative
#print axioms GI.Height.Alignment.supplement
#print axioms GI.Height.Alignment.Supports.recover
#print axioms GI.Height.Alignment.selected_equivariant
#print axioms GI.Height.Alignment.Independent.main_unique
#print axioms GI.Height.Alignment.proper_main
#print axioms GI.Height.Alignment.Independent.action_height
#print axioms GI.Height.Alignment.Independent.transfer_fraction
#print axioms GI.Height.Alignment.Independent.unselected_drop
#print axioms GI.Height.Alignment.Independent.common_drop
#print axioms GI.Height.Alignment.Independent.pure_assignments
#print axioms GI.Height.Alignment.common
#print axioms GI.Height.Alignment.passes_iff
#print axioms GI.Height.Alignment.weight_bits

end GI.Verify.AlignmentBudget
