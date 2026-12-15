import GITheory.Table.Label.Injections

/-!
# The common and active domains in the injection formulation

Agreement on D descends to every subset, including subsets not
preserved by the labeling subgroup. If the active and common sets are
both invariant, their pointwise stabilizers supply the domain data
needed by the algorithm. Disjointness is unnecessary for this step.
-/

namespace GI.Tables.Label

variable {H I J : Type} [Group H] {n : ℕ} {ρ : RightAction H (Fin n)}
    {D A C : Finset (Fin n)} {U : Subgroup H} {x y : H}

theorem restrict_subset (hc : C ⊆ D) (h : injections ρ D U x ⊆ injections ρ D U y) :
    injections ρ C U x ⊆ injections ρ C U y := by
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨b,hb,he⟩ := h (show restrict ρ D (a * x) ∈ injections ρ D U x from ⟨a,ha,rfl⟩)
  exact ⟨b,hb,(restrict_eq ρ C _ _).mpr
    (((restrict_eq ρ D _ _).mp he).mono (ρ.atPoints_anti hc))⟩

theorem restrict_agreement (hc : C ⊆ D) (h : injections ρ D U x = injections ρ D U y) :
    injections ρ C U x = injections ρ C U y :=
  Set.Subset.antisymm (restrict_subset hc h.le) (restrict_subset hc h.ge)

theorem Preserves.union (ha : Preserves ρ U A) (hc : Preserves ρ U C) :
    Preserves ρ U (A ∪ C) := by
  intro g hg
  rw [RightAction.mem_stabilizer,Subset.act_union,
    (show (Subset.action ρ).act A g = A from ha hg), (show (Subset.action ρ).act C g = C from hc hg)]

theorem restriction_domain (ha : Preserves ρ U A) (hc : Preserves ρ U C) :
    Domain ρ A (restriction ρ (A ∪ C) U) (restriction ρ C U) (ρ.atPoints C) := by
  have h₁ := ρ.atPoints_anti (Finset.subset_union_left (s₁ := A) (s₂ := C))
  have h₂ := ρ.atPoints_anti (Finset.subset_union_right (s₁ := A) (s₂ := C))
  refine ⟨sup_le (preserves_of_fixed h₁) ha, sup_le (h₂.trans Subgroup.le_normalizer)
    hc.normalizes, ?_, ?_⟩
  · rw [restriction,restriction,← sup_assoc,sup_of_le_left h₂]
  · rintro g ⟨hg,hg'⟩
    apply Subgroup.mem_sup_left
    rw [ρ.mem_atPoints]
    intro x hx
    exact (Finset.mem_union.mp hx).elim ((ρ.mem_atPoints _ _).mp hg' x)
      ((ρ.mem_atPoints _ _).mp hg x)

structure Legal (ρ : RightAction H (Fin n)) (D C : Finset (Fin n)) (U : Subgroup H)
    (L : Side H I) : Prop where
  nodup : L.rows.Nodup
  distinct : ∀ ⦃i j⦄, i ∈ L.rows → j ∈ L.rows →
    injections ρ D U (L.label i) = injections ρ D U (L.label j) → i = j
  common : ∀ ⦃i j⦄, i ∈ L.rows → j ∈ L.rows →
    injections ρ C U (L.label i) = injections ρ C U (L.label j)

namespace Legal

variable {L : Side H I} (h : Legal ρ D C U L)

include h

theorem separated (hd : Preserves ρ U D) : L.Distinct (restriction ρ D U) :=
  ⟨h.nodup,fun _ _ hi hj e => h.distinct hi hj ((injections_eq hd _ _).mpr e)⟩

theorem same (hc : Preserves ρ U C) : L.Common (restriction ρ C U) :=
  fun _ _ hi hj => (injections_eq hc _ _).mp (h.common hi hj)

end Legal

end GI.Tables.Label
