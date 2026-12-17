import GITheory.FPT.Classification
import GITheory.FPT.Local
import GIReduce.Bound.Height.Equations.Resolver
import GIReduce.Bound.Height.Equations.Potential
import GIReduce.Bound.Height.Meeting.Recovery

/-!
# Late rows and elementary splitting

This audit checks the computed selection, restoration and common
calls in their original frames. The expanded comparison is an
explicit input to the final late fragments. Top services and
recursive callbacks remain parameters of the ordinary node.
-/

namespace GI.Verify.HeightLate

open GI.Faithful GI.Faithful.Ordinary GI.Height GI.Bound GI.Faithful.Linked

variable {d k a : ℕ} {j u : Internal d} {F : Frame j} {R : Frame u}
    (x : F.RowSource) (A : (x.presented true).Side)
    (models : GI.CFSG.Factors) (outer : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (h : x.Contains true) (ha : x.Aligned true A)

theorem selection (i t : x.Row true) :
    (x.selected A i = true ↔ (x.schedule models outer h A ha).links.Selected i) ∧
    (x.lateClass A i t = true ↔ (x.schedule models outer h A ha).links.Related i t) :=
  ⟨x.selected_iff A models outer h ha i,x.lateClass_iff A models outer h ha i t⟩

theorem generators :
    listGroup (x.lateRelations A) = (x.schedule models outer h A ha).denominator ∧
    (x.lateRelations A).length ≤ (F.degree+F.markCount true)^2 :=
  ⟨x.lateRelations_eq A models outer h ha,x.lateRelations_short A⟩

variable (s : F.Stage true) (w : GeneratorCoset (j.cover.group × j.cover.group))
    (J : s.Joined w) (fee : ℕ) (z : Answer (s.PairedRows w)) (f : J.Answers)
    (ord : GI.Simple.ExceptionalOrder.{0} d a)

theorem restoration (hz : values z = s.expandedGoal w J)
    (hf : ∀ q ∈ (J.answer fee z).requests f, q.job.Good (f q)) :
    values ((J.answer fee z).run f) = s.goal w :=
  s.joined_exact w J fee z f hz hf

include models in
theorem restoration_budget :
    Tables.Compact (j.degree+j.degree) ((J.answer fee z).run f) ∧
    (J.answer fee z).localCost f ≤ 3*fee ∧
    ((J.answer fee z).requests f).length ≤ 2 ∧
    (((J.answer fee z).requests f).map (fun q => q.frame.taskMass)).sum ≤
      2*(20480*F.activeMass true) :=
  ⟨s.joined_short w J fee z f,(J.answer_price fee z f).1,(J.answer_price fee z f).2,
    s.joined_total w J fee z f models⟩

include models ord in
theorem restoration_edge (t : J.Ticket) (hm : 0 < t.frame.taskMass) :
    F.OrdinaryEdge t.frame a ∧ t.frame.taskLabel.rank < F.taskLabel.rank ∧
      t.frame.taskPotential + 1/64 ≤ F.taskPotential :=
  let edge := s.joined_edge w J ord models t hm
  ⟨edge,edge.rank,t.drop hm⟩

variable (C : (x.presented true).Common) (T : C.presented.Cuts)
    (U V : GeneratorCoset C.group)

theorem common_generators :
    listGroup T.relations = T.denominator ∧
    T.relations.length ≤ (x.layer true).count*(F.degree+F.markCount true)^2 :=
  ⟨T.generated,T.relations_short⟩

theorem common_result (r : (T.request U V).Reply) :
    Tables.Compact (F.degree+F.markCount true) (T.merged U V C.host r) ∧
    ((T.request U V).Good r →
      values (T.merged U V C.host r) =
        {g | g ∈ U.solutions ∧ ∃ t ∈ V.solutions, T.Rel g t}) :=
  ⟨T.merged_short U V C.host r,fun hr => T.merged_exact U V C.host hr⟩

include models ord h in
theorem common_edge (hp : T.Cheap F.taskPotential) (entry : R.Entry F)
    (hm : 0 < (T.frame U V).taskMass) :
    R.OrdinaryEdge (T.frame U V) a ∧
    (T.frame U V).taskMass ≤ 20480*F.activeMass true ∧
    (T.frame U V).taskPotential + 1/64 ≤ F.taskPotential ∧
    (T.frame U V).taskLabel.rank < R.taskLabel.rank :=
  let edge := x.meeting_edge C T U V ord models h hp entry hm
  ⟨edge,x.meeting_mass C T U V models h,T.frame_drop U V hp hm,edge.rank⟩

variable {q c C' : Rules} {ht : F.Exact} {hd : 5 ≤ d} {p v : Monomial}

theorem pending (K : F.EquationKit hd k q p v)
    (B : R.Bridge F C' (Frame.simultaneous c q))
    (g : ∀ t : F.Open ht hd k, R.ShortProgram C' t.Reply)
    (t : F.Pending ht hd k) (b : R.ShortAnswers C') :
    let l := (K.resolver B g t).visits b
    l.length ≤ 1 ∧ (l.map Frame.Open.allowance).sum ≤ t.allowance ∧
      (l.map Frame.Open.equations).sum ≤ t.equations :=
  ⟨(K.resolver B g t).length b,(K.resolver B g t).charge b,(K.resolver B g t).equations b⟩

#print axioms selection
#print axioms generators
#print axioms restoration
#print axioms restoration_budget
#print axioms restoration_edge
#print axioms common_generators
#print axioms common_result
#print axioms common_edge
#print axioms pending
#print axioms Frame.RowSource.common_cheap
#print axioms Frame.RowSource.common_profile
#print axioms Frame.Equation.price
#print axioms Frame.Equation.copy_price
#print axioms GI.Tasks.Branch.Fragment.chain
#print axioms Frame.RowSource.meeting
#print axioms Frame.RowSource.aligned_call
#print axioms Frame.RowSource.aligned_correct
#print axioms Frame.direct_late
#print axioms Frame.duplicate_late

end GI.Verify.HeightLate
