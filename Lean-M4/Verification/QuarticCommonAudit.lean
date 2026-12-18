import GITheory.FPT.Classification
import GITheory.FPT.Local
import GIReduce.Bound.Height.AlignedTables.Quartic.Common.Ready

/-!
# Independent checks of the stabilized common comparison

Inspect a rejected trace and the prices for arbitrary input cosets.
At a fixed packet, compare the *executed* answer against equality of
the two top and residual actions, including the representative shifts.
-/

namespace GI.Verify.QuarticCommon

open Function GI.Height GI.Bound GI.Faithful GI.Faithful.Linked
open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

variable {d a e : ℕ} {j v : Internal d} {F : Frame v} {R : Frame j}
    {p : Monomial} {r : Tables.Rates} {c : Rules}
    (x : F.RowSource) (ord : Simple.ExceptionalOrder.{0} d a)
    (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (h : x.Contains true) (B : (x.presented true).Side) (hb : x.Aligned true B)
    (C : (x.presented true).Common) (U V : GeneratorCoset C.group)
    (scope : R.Raised F p e) (grant : Raised.Budget a p e r c j)
    (T : Tables.Reduction r d) (f : R.ShortAnswers c)

theorem failed_test
    (hn : ¬ (Surjective (C.projection.top.comp (listGroup U.generators).subtype) ∧
      Surjective (C.projection.top.comp (listGroup V.generators).subtype))) :
    let D := (x.commonTrial ord main estimates h B hb C U V).solve ord scope grant T
    D.run f = none ∧ D.requests f = [] ∧ D.localCost f = 0 := by
  have hz : x.commonTrial ord main estimates h B hb C U V = .empty := by
    unfold RowSource.commonTrial
    split
    · split
      · exact (hn ⟨(C.numbered.topTest_iff _ _).mp (by assumption),
          (C.numbered.topTest_iff _ _).mp (by assumption)⟩).elim
      · rfl
    · rfl
  rw [hz]
  exact ⟨rfl,rfl,rfl⟩

theorem all_replies (hd : 5 ≤ d) (hp : T.Priced) :
    let D := (x.commonTrial ord main estimates h B hb C U V).solve ord scope grant T
    D.localCost f ≤ (Raised.comparisonWork a p r).eval (Scales.mk d).F j.measure ∧
    (D.requests f).length ≤ (Raised.comparisonCalls a p r).eval (Scales.mk d).P j.measure ∧
    (∀ y ∈ D.requests f, y.val.measure ≤ c.prices.bits.eval (Scales.mk d).P j.measure) ∧
    Tables.Compact (F.degree + F.markCount true) (D.run f) := by
  let z := x.commonTrial ord main estimates h B hb C U V
  have hc := z.priced ord scope grant T f hd hp
  exact ⟨hc.1,hc.2,fun y _ => y.property.bits,z.short ord scope grant T f⟩

variable (A : (x.presented true).Side) (ha : x.Aligned true A)
    {u : Perm (F.markCount true)} (l : A.Ready B u)
    (hl : (x.joinLate main estimates h A B ha hb).Correct l)

include hl

theorem tested :
    l.packet.C.numbered.topTest l.packet.C.projection.top l.first.generators = true ∧
    l.packet.C.numbered.topTest l.packet.C.projection.top l.second.generators = true :=
  ⟨(l.packet.C.numbered.topTest_iff _ _).mpr hl.first_top,
    (l.packet.C.numbered.topTest_iff _ _).mpr hl.second_top⟩

set_option maxHeartbeats 600000 in
theorem observed (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ y ∈ ((x.commonTrial ord main estimates h B hb l.packet.C l.first l.second).solve
      ord scope grant T).requests f, y.val.Good (f y)) :
    let D := (x.commonTrial ord main estimates h B hb l.packet.C l.first l.second).solve
      ord scope grant T
    letI := l.packet.C.host.injective.decidableEq
    let E := x.commonCuts main estimates h B hb l.packet.C
    values (D.run f) =
      {g | g * l.first.rep⁻¹ ∈ listGroup l.first.generators ∧
        ∃ w, w * l.second.rep⁻¹ ∈ listGroup l.second.generators ∧
          l.packet.C.projection.top g = l.packet.C.projection.top w ∧
          E.original g = E.original w} := by
  let := l.packet.C.host.injective.decidableEq
  have he := x.ready_exact ord main estimates h A B ha hb l hl
  apply (Trial.solve_exact _ ord scope grant T f he ht hp hf).trans
  ext g
  change (_ ∧ ∃ w, _ ∧ (x.commonCuts main estimates h B hb l.packet.C).Agree g w) ↔ _
  exact and_congr Iff.rfl (exists_congr fun w => and_congr Iff.rfl
    (Presented.Cuts.agree_iff _ (x.common_detected main estimates h B hb l.packet.C) g w))

#print axioms Presented.Common.Independent.keep
#print axioms Presented.Common.Inside.isolate
#print axioms Presented.Common.Inside.transfer
#print axioms Presented.Common.Inside.complete
#print axioms Numbered.topTest_iff
#print axioms Presented.Common.synchronize_top
#print axioms Presented.Common.agreement_image
#print axioms Presented.Common.compare_exact
#print axioms Presented.Side.fixed_top
#print axioms RowSource.common_exact
#print axioms RowSource.ready_exact
#print axioms failed_test
#print axioms all_replies
#print axioms tested
#print axioms observed

end GI.Verify.QuarticCommon
