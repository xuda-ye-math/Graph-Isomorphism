import GIReduce.Bound.Height.Joined.Quartic.Discrete
import GIReduce.Bound.Height.Joined.Quartic.Supplier

/-!
# Independent audit of late common comparison

Instantiate the pooled plan without a comparison parameter. Check the
actual translated target and all three trace inequalities at every entry.
A separate test covers the case where every selected class is a singleton.
-/

noncomputable section

namespace GI.Verification.QuarticJoinedAudit

open GI.Bound GI.Tasks GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Quartic

universe i

variable {d k : ℕ} {hd : 5 ≤ d} {j v : Internal d} {R : Frame j}
    (t : Raised.Plan) (q : Rules) (X : Tariff.Auxiliary.{i})

abbrev rate := Coverage.plan t (compareRate t) q

variable (S : Core (rate t q) hd k) (y : Mixed.Ticket R (Coverage.width t))
    (go : Mixed.Respond R (rate t q) (Coverage.width t) X (.inl y))

def actual : Supplier go S (compareRate t) y.frame :=
  let h := Coverage.covered t (compareRate t) q
  supplier S h.paths (h.late j) y go

variable (H : Frame v) (he : H.Exact) (entry : y.frame.Entry H)
    (scope : R.Raised H (Raised.Late.domain (rate t q)) (rate t q).depth)
    (w : GeneratorCoset (v.cover.group × v.cover.group))
    (f : R.ShortAnswers (rate t q).rules)

theorem accounting :
    let P := actual t q X S y go H he entry scope w
    let D := Mixed.family R (Coverage.width t) X
    P.body.localCost f ≤ (compareRate t).prices.work.eval (Scales.mk d).F j.measure +
      ((P.visits f).map (fun z => (go z).localCost f)).sum ∧
    (P.body.requests f).length ≤ (compareRate t).prices.calls.eval (Scales.mk d).P j.measure +
      ((P.visits f).map (fun z => ((go z).requests f).length)).sum ∧
    ((P.visits f).map (fun z => D.mass (D.next (.inl y) z)^4)).sum ≤
      ((20480*H.activeMass true : ℕ):ℝ)^4 := by
  intro P D
  exact ⟨P.localCost f True.intro,P.requests f True.intro,P.uniform_fourth f⟩

theorem expanded :
    let P := actual t q X S y go H he entry scope w
    let D := Mixed.family R (Coverage.width t) X
    let s := H.lateStage he
    let J := s.joined w S.models S.estimates
    ValidShort f P.body →
    (∀ z ∈ P.visits f, ValidShort f (go z) → D.Good (D.next (.inl y) z) ((go z).run f)) →
    ∀ g, g ∈ values (P.body.run f) ↔
      g.1 ∈ J.first.schedule.expanded ∧ g.2 ∈ J.second.schedule.expanded ∧
      ((s.left w).projection.read g.1 = (s.right w).projection.read g.2 ∧
       (s.left w).projection.value g.1 = (s.right w).projection.value g.2 * s.twist w) := by
  intro P D s J hf hg g
  exact Set.ext_iff.mp (P.valid f True.intro hf hg) g

theorem independent {G Q : Type} [Group G] [Group Q] [Finite G] {m s l n : ℕ}
    {x : Presented d m s l n G Q} {A B : x.Side} {Φ : ℝ} (J : A.Join B Φ)
    (ha : ∀ i j, J.first.schedule.links.Related i j → i = j)
    (hb : ∀ i j, J.second.schedule.links.Related i j → i = j)
    (u : Perm n) : J.expanded u = A.equality B u :=
  J.discrete_eq ha hb u

example : Iteration.count 0 0 = 3 := by decide
example : Iteration.count 1 0 + 1 = 12 := by decide

#print axioms actual
#print axioms accounting
#print axioms expanded
#print axioms independent
#print axioms RowSource.discrete_iff
#print axioms Presented.Common.Inside.restricted_complete
#print axioms Presented.Common.Inside.filter_exact
#print axioms Presented.Common.Inside.trial_exact
#print axioms RowSource.firstTrial_exact
#print axioms RowSource.secondTrial_exact
#print axioms RowSource.settle_exact
#print axioms RowSource.settle_price
#print axioms RowSource.final_intersection
#print axioms RowSource.joinedComparison
#print axioms Stage.solveExpanded
#print axioms Frame.Quartic.comparison_work
#print axioms Frame.Quartic.comparison_calls
#print axioms Frame.Quartic.supplier
#print axioms Frame.Quartic.originalComparison

end GI.Verification.QuarticJoinedAudit
