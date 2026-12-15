import GIReduce.Table.Block.SearchCost

/-!
# Trying the computed short hierarchies

The outer option distinguishes a failed search from a solved negative
table. Every successful search computes the complete compressed answer.
The uniform bound includes the hierarchy search even on the failing path.
-/

namespace GI.Tables.Attempt

open GI.Faithful GI.Bound

variable {G : Type} [Group G] {d s : ℕ} (R : Numbered d s G)
    (t : Tables.Input G) (hd : 1 ≤ d) (r : Rates)

def expand : Query (fun q : r.Request R t => q.val.Reply) (Option (Answer G)) :=
  .charge (t.buildUnits R * t.measure R ^ r.operation)
    (if h : t.shortHierarchy R then
      ((t.forest R h).expand r hd).bind fun z => .done (some z)
    else .done none)

variable (f : ∀ q : r.Request R t, q.val.Reply)

theorem succeeds : ((expand R t hd r).run f).isSome ↔ t.shortHierarchy R := by
  rw [expand, Query.run]
  split
  · rw [Query.run_bind, Query.run]
    exact iff_of_true rfl ‹_›
  · exact iff_of_false (by simp [Query.run]) ‹_›

theorem declined (h : ¬t.shortHierarchy R) :
    (expand R t hd r).requests f = [] := by
  rw [expand, Query.requests, dite_eq_right h, Query.requests]

theorem correct (h : ∀ q ∈ (expand R t hd r).requests f, q.val.Good s (f q))
    {a : Answer G} (ha : (expand R t hd r).run f = some a) : t.Good s a := by
  have hs := (succeeds R t hd r f).mp (Option.isSome_iff_exists.mpr ⟨a, ha⟩)
  rw [expand, Query.run, dite_eq_left hs, Query.run_bind, Query.run, Option.some.injEq] at ha
  rw [expand, Query.requests, dite_eq_left hs, Query.requests_bind, Query.requests, List.append_nil] at h
  exact ha ▸ (t.forest R hs).correct r hd f h

def prices (e : ℕ) : Prices := ⟨⟨0, 24 + e⟩, ⟨0, 5⟩, ⟨0, 13⟩⟩

def rates (e : ℕ) : Rates := ⟨prices e, ⟨0, 0⟩, e⟩

theorem within :
    Query.Within (fun q => q.val.measure R) f (expand R t hd r)
      ((prices r.operation).limits (Scales.mk d) (t.measure R)) := by
  have hn := t.min_measure R
  have hu : t.buildUnits R * t.measure R ^ r.operation ≤ t.measure R ^ (23 + r.operation) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Size.up (by omega) (t.build_bound R) (by decide))
  have h := Size.add (show 2 ≤ t.measure R by omega) hu
    (show t.measure R ^ (23 + r.operation) ≤ _ from le_rfl)
  rw [show 23 + r.operation + 1 = 24 + r.operation by omega] at h
  simp only [prices, Prices.limits, Monomial.eval, Nat.pow_zero, Nat.one_mul]
  apply Charges.raise _ h le_rfl le_rfl
  apply Charges.charge
  split
  · rename_i hs
    have he := (t.forest R hs).within r hd f
    simp only [Forest.prices, Prices.limits, Monomial.eval, Nat.pow_zero, Nat.one_mul] at he
    rw [Query.Within, Query.requests_bind, Query.requests, List.append_nil,
      Query.localCost_bind, Query.localCost, Nat.add_zero]
    exact he
  · exact Charges.done _

variable {p : Parameters} (S : Services p d) (e : ℕ)

def solve : Result (Option (Answer G)) :=
  Batch.execute (fun q : (rates e).Request R t => q.val.solve R S e) t.rows
    (expand R t hd (rates e))

theorem solve_succeeds : (solve R t hd S e).answer.isSome ↔ t.shortHierarchy R := by
  rw [solve, Batch.execute_answer]
  exact succeeds _ _ _ _ _

theorem solve_correct (hc : S.Correct)
    {a : Answer G} (ha : (solve R t hd S e).answer = some a) : t.Good s a := by
  rw [solve, Batch.execute_answer] at ha
  exact correct R t hd (rates e) _ (fun q _ => q.val.solve_correct R S e hc) ha

theorem solve_cost (h : 5 ≤ d) (hc : S.Correct) (hp : S.Priced) :
    (solve R t hd S e).tree.cost ≤
      ((rates e).tableWork p).eval (Scales.mk d).F (t.measure R) := by
  have ht := within R t hd (rates e)
    (fun q => (q.val.solve R S e).answer)
  have he : prices (rates e).operation = (rates e).mixed := rfl
  rw [he] at ht
  rw [solve, Batch.execute_cost]
  exact Prices.total_work (show 2 ≤ d by omega) (le_trans (by decide) (t.min_measure R))
    ht _ (shortWork p e) (fun q _ => q.val.solve_cost R S e h hc hp)

end GI.Tables.Attempt
