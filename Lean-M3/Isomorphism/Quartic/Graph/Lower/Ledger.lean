import Isomorphism.Quartic.Graph.Lower.Tasks
import Isomorphism.First.Quartic.LowerOps.Reply

/-!
# The request and time accounts of the scheduled jobs

The list of jobs has precisely the requests of the parent sweep.
A constant allowance is made for every slot, but the recursive
multiplier is charged only on successful trials.
-/

namespace GI.Quartic.Table.Lower.Round

open GI.Tables GI.Tables.Fixed

variable {r : Rates} (a : Round r) (H : Header r) (E F : ℕ)

theorem tasks_reply :
    (a.tasks H E F).flatMap Segments.Task.reply = replies a.j a.raw := by
  simp only [tasks, List.flatMap_assoc, List.flatMap_map, replies]
  rfl

theorem tasks_reply_length : ((a.tasks H E F).flatMap Segments.Task.reply).length ≤
    (a.tasks H E F).length * Case.budget H a.j.M := by
  apply Query.flatMap_length_le
  intro t ht
  obtain ⟨p, _, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
  exact a.reply_length H p.1 p.2 i

theorem cell_log (b e : a.Parent) :
    (List.finRange a.z.reps.length).flatMap (a.log b e) =
      (a.cell b e).requests a.j.g := by
  rw [cell, OrbitLayer.align, Query.requests]
  unfold log align
  cases transporter a.j.scope.base a.z.p.action b e with
  | none => simp [Query.requests]
  | some z =>
    change _ = (a.pair b z.rep).requests a.j.g
    rw [pair, Scope.gather, Query.requests, Query.requests_bind, Query.requests,
      List.append_nil, Collect.requests]

theorem tasks_log : (a.tasks H E F).flatMap Segments.Task.log = a.sweep.requests a.j.g := by
  rw [tasks, List.flatMap_assoc, sweep, OrbitLayer.advance, matrix, Query.requests_bind,
    Query.requests, List.append_nil, Collect.requests]
  apply List.flatMap_congr
  intro p _
  rw [List.flatMap_map]
  exact a.cell_log p.1 p.2

theorem cell_cost (b e : a.Parent) :
    ((List.finRange a.z.reps.length).map (a.cost b e)).sum ≤
      (a.cell b e).localCost a.j.g := by
  rw [cell, OrbitLayer.align, Query.localCost]
  apply le_trans _ (Nat.le_add_left _ _)
  unfold cost align
  cases transporter a.j.scope.base a.z.p.action b e with
  | none => simp
  | some z =>
    change _ ≤ (a.pair b z.rep).localCost a.j.g
    rw [pair, Scope.gather, Query.localCost, Query.localCost_bind, Query.localCost,
      Nat.add_zero, Collect.localCost]
    exact Nat.le_add_left _ _

private theorem sum_prices {α : Type} (l : List α) (cost : α → ℕ) :
    (l.map fun i => E + F * cost i).sum = l.length * E + F * (l.map cost).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul, List.map_cons,
      List.sum_cons, Nat.mul_add]
    omega

private theorem groups {α β : Type} (l : List α) (jobs : α → List β) (fee : β → ℕ)
    (cost : α → ℕ)
    (h : ∀ i, ((jobs i).map fee).sum ≤ (jobs i).length * E + F * cost i) :
    ((l.flatMap jobs).map fee).sum ≤
      (l.flatMap jobs).length * E + F * (l.map cost).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.length_append, Nat.add_mul,
      List.map_cons, List.sum_cons, Nat.mul_add]
    have := h i
    omega

theorem tasks_fee : ((a.tasks H E F).map Segments.Task.fee).sum ≤
    (a.tasks H E F).length * E + F * a.sweep.localCost a.j.g := by
  rw [sweep, OrbitLayer.advance, matrix, Query.localCost_bind, Query.localCost,
    Nat.add_zero, Collect.localCost, tasks]
  apply groups
  intro p
  rw [List.length_map, List.map_map]
  exact (sum_prices E F _ (a.cost p.1 p.2)).le.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (a.cell_cost p.1 p.2)) _)

end GI.Quartic.Table.Lower.Round
