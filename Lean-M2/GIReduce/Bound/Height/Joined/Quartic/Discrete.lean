import GITheory.FPT.Classification
import GITheory.FPT.Local
import GIReduce.Bound.Height.AlignedTables.Initial
import GIReduce.Bound.Height.Late.Supplier
import GITheory.Group.Height.Alignment.Parameters

/-!
# Independent rows in the late comparison

A selected class of size one imposes no condition. The same holds
for each unselected row. We check this case from the computed
relation on the rows, without a separate group membership test.
-/

namespace GI.Height.Alignment.Schedule

open GI.Faithful.Linked

variable {G Q I X : Type} [Group G] [Group Q] [DecidableEq I] [Finite G]
    {P : Projection G Q I X} {Φ : ℝ} (S : Schedule P Φ)

def Discrete : Prop := ∀ i j, S.links.Related i j → i = j

theorem discrete_mem (h : S.Discrete) (g : P.hull) : g ∈ S.expanded := by
  obtain ⟨a,ha⟩ := P.onto (P.read g)
  apply (S.discrepancy_iff _ a ha).mpr
  apply Links.parameters.mpr
  intro i
  obtain ⟨u,hu⟩ := S.links.onto i (Copies.rows P (Copies.discrepancy P g a ha) i)
  refine ⟨u,hu,?_⟩
  intro j hj
  obtain rfl := h i j hj
  exact congrArg (mainMap _) hu

end GI.Height.Alignment.Schedule

namespace GI.Faithful.Linked.Presented.Side.Join

variable {G Q : Type} [Group G] [Group Q] [Finite G] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} {A B : x.Side} {Φ : ℝ} (J : A.Join B Φ)

theorem discrete_eq (ha : J.first.schedule.Discrete) (hb : J.second.schedule.Discrete)
    (u : Perm n) : J.expanded u = A.equality B u := by
  ext p
  exact ⟨fun h => h.2.2,fun h =>
    ⟨J.first.schedule.discrete_mem ha _,J.second.schedule.discrete_mem hb _,h⟩⟩

end GI.Faithful.Linked.Presented.Side.Join

namespace GI.Faithful.Ordinary.Frame.RowSource

open GI.Height GI.Faithful.Linked

variable {d : ℕ} {j : Internal d} {F : Frame j} (x : F.RowSource)
    (A : (x.presented true).Side)

noncomputable def discrete : Bool :=
  (List.finRange (x.layer true).count).all fun i =>
    (List.finRange (x.layer true).count).all fun j =>
      !(x.lateClass A i j) || decide (i = j)

theorem discrete_iff (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (h : x.Contains true) (ha : x.Aligned true A) :
    x.discrete A = true ↔ (x.schedule main estimates h A ha).Discrete := by
  simp only [discrete,List.all_eq_true,List.mem_finRange,forall_const,Bool.or_eq_true,
    decide_eq_true_eq]
  constructor
  · intro hs i j he
    exact (hs i j).resolve_left (by rw [(x.lateClass_iff A main estimates h ha i j).mpr he]; decide)
  intro hs i j
  cases he : x.lateClass A i j with
  | false => exact .inl rfl
  | true => exact .inr (hs i j ((x.lateClass_iff A main estimates h ha i j).mp he))

end GI.Faithful.Ordinary.Frame.RowSource
