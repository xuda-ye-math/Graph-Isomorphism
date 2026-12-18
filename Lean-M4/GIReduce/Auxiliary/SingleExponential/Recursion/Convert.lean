import GIReduce.Auxiliary.SingleExponential.Recursion.Solve

/-!
# Using exact replies as restrictions

A smaller-degree side question may ask for a restriction only. Its exact
reply suffices. Test fullness by membership of the old generators in the
new subgroup. No ordering of either list, or choice of the successful
representative, affects this test.
-/

namespace GI.Auxiliary.SingleExponential.Recursion.Frame

open GI.FiniteAlgebra.Transport

variable {C : ℕ} {B : History C} {q : Instance} (x : Frame B q)

def spans (l : List q.G) := x.l.all (q.D.test l)

theorem spans_iff (l : List q.G) : x.spans l = true ↔ x.K ≤ listGroup l := by
  rw [spans, List.all_eq_true, ← x.top]
  rw [listGroup, Subgroup.closure_le]
  exact ⟨fun h g hg => (q.D.correct l g).mp (h g hg),
    fun h g hg => (q.D.correct l g).mpr (h hg)⟩

theorem spans_perm {l r : List q.G} (hp : l.Perm r) : x.spans l = x.spans r := by
  apply Bool.eq_iff_iff.mpr
  rw [x.spans_iff,x.spans_iff]
  have hs : {g | g ∈ l} = {g | g ∈ r} := Set.ext fun _ => hp.mem_iff
  rw [listGroup,listGroup,hs]

theorem output_sub {l : List q.G} {r : q.G} (he : RightSet (listGroup l) r = x.solutions) :
    r ∈ RightSet x.K x.z ∧ listGroup l ≤ x.K := by
  have hr : r ∈ x.solutions := he ▸ mem_rightSet_self _ _
  refine ⟨hr.2,?_⟩
  intro g hg
  have hm : g*r ∈ x.solutions := he ▸ (mul_mem_rightSet _ _ _).mpr hg
  have hk := hm.2
  rw [rightSet_eq_of_mem hr.2, mul_mem_rightSet] at hk
  exact hk

def restrict (a : x.Answer) : x.Restriction := by
  obtain ⟨a,he,_⟩ := a
  cases a with
  | none => exact .empty he.symm
  | some a =>
    obtain ⟨l,r⟩ := a
    change RightSet (listGroup l) r = x.solutions at he
    obtain ⟨hr,hl⟩ := x.output_sub he
    if h : x.spans l then
      have eq := le_antisymm hl ((x.spans_iff l).mp h)
      refine .full ?_
      rw [rightSet_eq_of_mem hr, ← eq, he]
      exact Set.inter_subset_left
    else
      exact .proper l r (lt_of_le_not_ge hl (mt (x.spans_iff l).mpr h)) hr he.symm.subset

theorem proper_may_reject (l : List q.G) (z : q.G) (h : listGroup l < x.K)
    (hz : z ∈ RightSet x.K x.z) (he : x.solutions = ∅) :
    (x.cut l z h.le).solutions = ∅ :=
  (x.cut_target l z h.le hz (by rw [he]; exact Set.empty_subset _)).trans he

end GI.Auxiliary.SingleExponential.Recursion.Frame
