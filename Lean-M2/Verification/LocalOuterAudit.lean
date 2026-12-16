import GITheory.FPT.Classification
import GITheory.FPT.Scale
import GITheory.Group.Height.Outer.Restricted
import GITheory.Group.Height.Section.Closure
import GITheory.Group.Height.Outer.Giant
import GITheory.Group.Height.Outer.Payment

/-!
# Independent checks of the local outer height estimate

The first statements quantify all subgroups of an outer group without
assuming simplicity or a description of the group. The section and
position checks state the numerical hypothesis without the local
budget abbreviations.
-/

namespace GI.Verify.LocalOuter

open GI.Height GI.Height.OuterBudget GI.Simple

variable {T S G I : Type} [Group T] [Finite T] [Group S] [Finite S]

theorem small (h : Nat.card T ≤ 2^1024) (U : Subgroup (MulAut T ⧸ inner T)) :
    height U ≤ 2^36 :=
  height.le_iff.mpr (Fits.of_small h U)

theorem alternating {v : ℕ} (hv : 5 ≤ v) (f : T ≃* alternatingGroup (Fin v))
    (U : Subgroup (MulAut T ⧸ inner T)) : height U ≤ 2^36 := by
  obtain ⟨_,hh,hb⟩ := alternating_steps hv f
  exact (height.le_iff.mpr (hh U)).trans hb

theorem solvable (h : Group.IsSolvable (MulAut T ⧸ inner T)) :
    ∃ e : ℕ, e^2 ≤ 256 * max (2^64) (volume T) ∧
      ∀ U : Subgroup (MulAut T ⧸ inner T), height U ≤ e := by
  obtain ⟨e,he,hf⟩ := Low.of_solvable h
  exact ⟨e,he,fun U => height.le_iff.mpr (hf U)⟩

variable [IsSimpleGroup S] [Group.IsPerfect S]

theorem excluded {e t : ℕ} (he : e^2 ≤ 256 * max (2^64) (volume T))
    (hu : ∀ U : Subgroup (MulAut T ⧸ inner T), height U ≤ e)
    (ht : cutoff ≤ t) (hv : volume T ≤ t)
    (ho : ¬ 5 ≤ letters S) (hs : 15*t < 16*volume S)
    (U : Subgroup (MulAut T ⧸ inner T)) (p : U →* S) : ¬ Function.Surjective p := by
  have h : Low T := ⟨e,he,fun D => height.le_iff.mp (hu D)⟩
  exact fun hp => h.no_large_section ho ht hv hs ⟨U,p,hp⟩

variable [Group G] [Finite I] [IsSimpleGroup T] [Group.IsPerfect T]

omit [Finite T] [Finite S] in
theorem position {M : Subgroup G} [M.Normal] (e : M ≃* (I → T))
    (p : G →* S) (hp : Function.Surjective p) (hm : M ≤ p.ker)
    (hc : Subgroup.centralizer (M : Set G) ≤ p.ker)
    (hn : ∀ U : Subgroup (MulAut T ⧸ inner T), ∀ f : U →* S, ¬ Function.Surjective f) :
    ∃ q : (indexPerm e).range →* S, Function.Surjective q ∧
      ∀ g, q ((indexPerm e).rangeRestrict g) = p g := by
  apply descend_range _ p hp
  apply index_kernel_of_no_section e p hp hm hc
  rintro ⟨U,f,hf⟩
  exact hn U f hf

theorem paid [Finite G] {F : Subgroup G} [F.Normal]
    (p : F →* T) (hp : Function.Surjective p)
    (h : Nat.card T ≤ 2^1024 ∨ 5 ≤ letters T ∨ ¬ TypeI T)
    (n m k u v : ℕ) (hn : GI.CFSG.Scale.floor ≤ n) (he : n = m + k)
    (hf : volume F ≤ k) (hu : price T ≤ u) (hv : v ≤ u)
    (ha : At (v + slack m) (G ⧸ F)) : Paid (u + slack n - 1) p := by
  refine coarse_paid_of_low p hp ?_ n m k u v hn he hf hu hv ha
  intro ht
  rcases h with hs|hl|hi
  · exact (Low.of_small hs).at_floor
  · exact (Low.of_alternating hl).at_floor
  exact (hi ht).elim

section Closure

variable (models : GI.CFSG.Factors)
  (localBound : ∀ (V : Type) [Group V] [Finite V] [IsSimpleGroup V] [Group.IsPerfect V],
    ¬ 5 ≤ letters V → 2^1024 < Nat.card V →
      ∀ U : Subgroup (MulAut V ⧸ inner V),
        height U ^ 2 ≤ 256 * max (2^64) (Nat.log 2 (Nat.card V)))

include models localBound

theorem proper (ho : ¬ 5 ≤ letters S) (hi : ¬ TypeI S)
    (U : Subgroup (MulAut S)) (hn : ¬ inner S ≤ U) : height U < price S :=
  proper_nonalt_of_estimates models (estimates_iff_large.mpr localBound).at_floor ho hi U hn

theorem retained {A B : Type} [Group A] [Finite A] [Group B] [Finite B]
    (f : A →* B) (j : ℕ) : (residual j A).map f ≤ residual j B :=
  Subgroup.map_le_iff_le_comap.mpr
    (residual.preserved_of_estimates models (estimates_iff_large.mpr localBound).at_floor f j)

theorem section_bound {A B : Type} [Group A] [Finite A] [Group B] [Finite B]
    (D : Subgroup A) (p : D →* B) (hp : Function.Surjective p) : height B ≤ height A :=
  height.section_of_estimates models (estimates_iff_large.mpr localBound).at_floor ⟨D,p,hp⟩

theorem permutation {X : Type} [Finite X]
    (D : Subgroup (Equiv.Perm X)) (B : Subgroup D) [B.Normal] :
    height (D ⧸ B) ≤ 2 ^ 564 * GI.CFSG.Scale.cube * (Nat.log 2 (Nat.card X) + 1) :=
  height.perm_section_of_estimates models (estimates_iff_large.mpr localBound).at_floor
    ⟨D,QuotientGroup.mk' B,QuotientGroup.mk'_surjective _⟩

end Closure

#print axioms proper
#print axioms retained
#print axioms section_bound
#print axioms permutation
#print axioms GI.Height.OuterBudget.low_iff_sections
#print axioms small
#print axioms alternating
#print axioms solvable
#print axioms excluded
#print axioms position
#print axioms paid
#print axioms GI.Height.OuterBudget.Estimates.of_models
#print axioms GI.Height.Giant.Chosen.abelian_of_estimates

end GI.Verify.LocalOuter
