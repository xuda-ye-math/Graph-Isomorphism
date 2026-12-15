import GIReduce.Bound.Ordinary.Enlarge.Small.Walk.Compatibility

/-!
# Screened linked comparisons

Check the empty and rejected paths on arbitrary replies. Expand the
solution sets at a positive radius and on the full input. The final
comparison with the original solver is an equality of query trees.
-/

namespace GI.Verification.SmallWalk

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Linked

variable {G Q : Type} [Group G] [Group Q] {d m s k n l : ℕ}
    {t : Linked.Input d m s k n G Q} {A : Parts t.S.rows (Fin l)}
    {j : Internal d} {F : Frame j} {c : Rules} {r : Tables.Rates}
    {T : Tables.Reduction r d} {p : Monomial} (R : t.Turns A F c T p)
    (i : Fin k) (b : Fin n → Bool) (u : ℕ) (f : ∀ y : F.Request c, y.val.Reply)

theorem rejected (z : GeneratorCoset (t.S.isotropy i)) (h : t.screen A i u z = false) :
    let q := R.turn i b u (some z)
    q.run f = none ∧ q.requests f = [] ∧ q.localCost f = t.width^(14+r.operation) := by
  simp [Linked.Input.Turns.turn, h, Query.run, Query.requests, Query.localCost]

theorem empty (h : (R.walk i b u).run f = none) (v : ℕ) :
    let q := R.walk i b (u+v)
    q.run f = none ∧ q.requests f = (R.walk i b u).requests f ∧
      q.localCost f = (R.walk i b u).localCost f + v * t.width^(14+r.operation) := by
  induction v with
  | zero => simpa only [Nat.add_zero, zero_mul, and_self, and_true] using h
  | succ v ih =>
    obtain ⟨he, hq, hw⟩ := ih
    rw [show u + v.succ = (u+v)+1 from rfl, Linked.Input.Turns.walk]
    simp only [Query.run_bind, Query.requests_bind,
      Query.localCost_bind, he, hq, hw, Linked.Input.Turns.turn, Query.run, Query.requests,
      Query.localCost, List.append_nil, Nat.succ_mul, Nat.add_zero, Nat.add_assoc, and_self]

theorem rooted (ht : T.Correct) (hp : T.Priced)
    (hf : ∀ y ∈ (R.walk i b (u+1)).requests f, y.val.Good (f y)) :
    (GeneratorCoset.interpret ((R.walk i b (u+1)).run f)).solutions =
      {g | ∀ v ∈ A.ball i (u+1), ∀ x, t.incidence v x = true →
        t.source x = b (t.S.points.act x g.val)} := by
  rw [← values, R.walk_exact i b (u+1) f ht hp hf]
  ext g
  simp only [A.rooted_succ, Set.mem_ofPred_eq, System.holds, t.incidence_eq]

theorem expanded (hd : 5 ≤ d) (ht : T.Correct) (hp : T.Priced) :
    let q := R.solve
    ((∀ y ∈ q.requests f, y.val.Good (f y)) →
      (GeneratorCoset.interpret (q.run f)).solutions =
        {g | ∀ i x, t.incidence i x = true → t.source x = t.target (t.S.points.act x g)}) ∧
    (∀ z, q.run f = some z → z.generators.length ≤ m^2) ∧
    q.localCost f ≤ (Linked.Input.linkedWork r p).eval (Scales.mk d).F j.measure ∧
    (q.requests f).length ≤ (Linked.Input.linkedCalls r p).eval (Scales.mk d).P j.measure := by
  refine ⟨?_, R.solve_short f, R.solve_priced f hd hp⟩
  intro hf
  apply (R.solve_exact f ht hp hf).trans
  simp only [Linked.Input.solutions, System.solutions, System.holds, t.incidence_eq]

#print axioms rejected
#print axioms empty
#print axioms rooted
#print axioms expanded
#print axioms GI.Faithful.Linked.Input.Turns.joined_length
#print axioms GI.Faithful.Linked.Input.Turns.solve_exact
#print axioms GI.Faithful.Linked.Input.Turns.solve_short
#print axioms GI.Faithful.Linked.Input.Turns.solve_priced
#print axioms GI.Faithful.Linked.Input.Routed.turns_solve

end GI.Verification.SmallWalk
