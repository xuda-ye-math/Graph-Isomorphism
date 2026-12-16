import GIReduce.Bound.Quartic.Driver.Stage

/-!
# Exact traces of the quartic dispatcher

Filtering an adaptive trace retains its order and multiplicity.
Each skipped occurrence contributes its own direct charge. These
identities hold for arbitrary supplied replies before recursive execution.
-/

namespace GI.Quartic

open GI.Faithful

variable {d : ℕ} {p : Parameters}

def retain (hd : 5 ≤ d) (x : Faithful.Input d) (y : Proposal p x) : Option (Child x) :=
  if h : route (requestScale d) x.degree y.val.degree = .recurse then
    some ⟨y.val, original_edge hd h⟩
  else none

def fallbackFee (e : ℕ) (x : Faithful.Input d) (y : Proposal p x) : ℕ :=
  if route (requestScale d) x.degree y.val.degree = .recurse then 0
  else (Quartic.Window.solve e y.val).2

section

variable (e : ℕ) (hd : 5 ≤ d) (x : Faithful.Input d) (f : Children x) (y : Proposal p x)

theorem handle_requests :
    (handle e hd x y).requests f = (retain hd x y).toList := by
  unfold handle retain
  split <;> rfl

theorem handle_fee :
    (handle e hd x y).localCost f = fallbackFee e x y := by
  unfold handle fallbackFee
  split <;> rfl

theorem handle_answer :
    Query.induced (handle e hd x) f y =
      if h : route (requestScale d) x.degree y.val.degree = .recurse then
        f ⟨y.val, original_edge hd h⟩
      else (Quartic.Window.solve e y.val).1 := by
  unfold Query.induced handle
  split <;> rfl

end

namespace Expansion

variable (S : Expansion p d) (e : ℕ) (hd : 5 ≤ d) (x : Faithful.Input d)

theorem solve_small (hp : x.degree + 2 ≤ requestScale d) :
    ((S.driver e hd).solve x).answer = (Quartic.Window.solve e x).1 ∧
    ((S.driver e hd).solve x).tree.cost = (Quartic.Window.solve e x).2 := by
  rw [Driver.answer_eq, Driver.cost_eq, S.step_small e hd x hp]
  simp [Query.run, Query.localCost, Query.requests]

variable (hs : 1 < x.degree) (hp : requestScale d < x.degree + 2)

theorem requests_large (f : Children x) :
    ((S.driver e hd).step x).requests f =
      ((S.expand x hs hp).requests (Query.induced (handle e hd x) f)).filterMap
        (retain hd x) := by
  rw [S.step_large e hd x hs hp, Query.requests_substitute, List.filterMap_eq_flatMap_toList]
  simp only [handle_requests]

theorem local_large (f : Children x) :
    ((S.driver e hd).step x).localCost f =
      (S.expand x hs hp).totalCost (Query.induced (handle e hd x) f) (fallbackFee e x) := by
  rw [S.step_large e hd x hs hp, Query.localCost_substitute, Query.totalCost]
  simp only [handle_fee]

theorem run_large (f : Children x) :
    ((S.driver e hd).step x).run f =
      (S.expand x hs hp).run (Query.induced (handle e hd x) f) := by
  rw [S.step_large e hd x hs hp, Query.run_substitute]

/-- The actual children are precisely the filtered list, each evaluated
once at its own input and in the order of the parent dialogue. -/
theorem solve_large :
    let D := S.driver e hd
    let g := Query.induced (handle (p := p) e hd x) (D.service x)
    let q := S.expand x hs hp
    D.solve x = Batch.finish x.degree
      ⟨q.run g, q.totalCost g (fallbackFee e x),
        ((q.requests g).filterMap (retain hd x)).map (fun z => (D.solve z.val).tree)⟩ := by
  dsimp only
  rw [Driver.solve_eq, S.run_large e hd x hs hp, S.local_large e hd x hs hp,
    S.requests_large e hd x hs hp]
  rfl

end Expansion
end GI.Quartic
