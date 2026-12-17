import GITheory.FPT.Classification
import GITheory.FPT.Local
import GIReduce.Bound.Height.AlignedTables.Quartic.Classes.Expansion

/-!
# Checks of the joined-class panel

The preimage check keeps both the top and the active-name permutation.
The second check reinstates the original side by its quotient constraint.
The last check uses the actual generator lists on a scheduled row source.
-/

namespace GI.Verify.QuarticClasses

open GI.Height GI.Height.Alignment GI.Faithful GI.Faithful.Linked

section
variable {G Q : Type} [Group G] [Group Q] [Finite G] [DecidableEq G]
    {d m s k n : ℕ} {x : Presented d m s k n G Q} {Φ : ℝ}
    {S : Schedule x.P Φ} (D : Presented.Classes S)

theorem restricted (U : Subgroup Q) (M : Numbered d s U) :
    (D.panel.preimage U).Complete ∧
    (D.preimage_numbered U M).gens.length ≤ (s+n)^2 ∧
    listGroup (D.preimage_numbered U M).gens = ⊤ ∧
    ∀ g : x.P.hull, (g ∈ S.expanded ∧ x.P.read g ∈ U) ↔
      ∃ w : U.comap D.panel.top,
        x.P.read (D.includeHull w.val) = x.P.read g ∧
        D.cuts.action (D.includeHull w.val) = D.cuts.action g := by
  refine ⟨D.preimage_complete U,D.preimage_short U M,(D.preimage_numbered U M).generated,?_⟩
  intro g
  rw [D.expanded_iff]
  constructor
  · rintro ⟨⟨w,hw,ha⟩,hg⟩
    exact ⟨⟨w,show D.panel.top w ∈ U from hw.symm ▸ hg⟩,hw,ha⟩
  rintro ⟨w,hw,ha⟩
  exact ⟨⟨w.val,hw,ha⟩,hw ▸ (show x.P.read (D.includeHull w.val) ∈ U from w.property)⟩

theorem restored (g : x.P.hull) :
    (∃ a : G, x.P.lift a = g) ↔
    (∃ w : D.joined.P.hull, D.joined.P.read w = x.P.read g ∧
      D.cuts.action (D.includeHull w) = D.cuts.action g) ∧
    QuotientGroup.mk' S.denominator g ∈ x.P.lift.range.map (QuotientGroup.mk' S.denominator) := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨⟨D.joined.P.lift a,rfl,rfl⟩,_,⟨a,rfl⟩,rfl⟩
  rintro ⟨hc,hq⟩
  exact (S.restore ((D.expanded_iff g).mpr hc)).mp hq
end

open GI.Faithful.Ordinary

theorem computed {d : ℕ} {j : Internal d} {F : Frame j} (x : F.RowSource)
    (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (h : x.Contains true) (A : (x.presented true).Side) (ha : x.Aligned true A) :
    let D := x.classes main estimates h A ha
    D.panel.Complete ∧ D.cuts.Detected ∧ D.labels.same = x.lateClass A ∧
      D.cuts.select = x.selected A ∧
      listGroup (x.lateRelations A) = (x.schedule main estimates h A ha).denominator ∧
      (x.lateRelations A).length ≤ (F.degree + F.markCount true)^2 :=
  ⟨(x.classes main estimates h A ha).complete,(x.classes main estimates h A ha).detected,rfl,rfl,
    x.lateRelations_eq A main estimates h ha,x.lateRelations_short A⟩

#print axioms Presented.Classes.complete
#print axioms Presented.Classes.preimage_numbered
#print axioms Presented.Classes.lift_labels
#print axioms Presented.Classes.matching_rows
#print axioms Presented.Classes.action_one
#print axioms Presented.Classes.kernel_compatible
#print axioms Presented.Classes.action_lift
#print axioms Presented.Classes.expanded_iff
#print axioms restricted
#print axioms restored
#print axioms computed

end GI.Verify.QuarticClasses
