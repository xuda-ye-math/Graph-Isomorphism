import GIReduce.Bound.Quartic.Exact.Intersection

/-!
# Exact solver and cyclic projection audit

Expose the price hypotheses on the two underlying routines, the
first intermediate packet and its conversion fee, and the action
of the second pass on each short request. Exponents precede the
parameter and every local realization in the final statement.
-/

namespace GI.Verification.QuarticExactAudit

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Quartic

variable {d : ℕ} {c : Rules} (hd : 5 ≤ d) (A : Ordinary.Exact.Solver c d)
    (e : ℕ) (layers : Monomial)

theorem first (x : Faithful.Input d) (hs : 1 < x.degree)
    (f : ∀ j : First (Quartic.Exact.parameters c e layers) x, j.val.Reply) :
    let t := terminal hd x hs
    let q := Quartic.Exact.perform hd A e layers t hs.le
    let u := A.expand _ t.frame (cut_exact t)
    let g := Query.induced (Quartic.Exact.convert (c := c) hd e layers t hs.le) f
    (q.requests f).map Subtype.val = (u.requests g).map (fun z => z.val.internal) ∧
    q.localCost f = t.conversionFee e +
      (u.localCost g + ((u.requests g).map (fun z => z.val.conversionFee e)).sum) := by
  dsimp only
  rw [Quartic.Exact.perform_requests, List.map_map, Quartic.Exact.perform_cost]
  exact ⟨rfl, rfl⟩

theorem second (j : Internal d)
    (f : ∀ r : Request (Quartic.Exact.parameters c e layers) j, r.val.Reply) :
    let q := (Quartic.Exact.wholeTop hd A e layers).expand j
    let u := A.expand j (whole j) (whole_exact j)
    let g := fun z : (whole j).Request c => f (Quartic.Exact.asSecond hd e layers j z)
    (q.requests f).map Subtype.val = (u.requests g).map Subtype.val ∧
      q.localCost f = u.localCost g := by
  dsimp only
  rw [Quartic.Exact.whole_requests, List.map_map, Quartic.Exact.whole_cost]
  exact ⟨rfl, rfl⟩

include hd in
theorem projected (k : ℕ) (a : Monomial) (B : OrdinaryProjection d k) (hb : B.Correct)
    (hp : ∀ n t h he, (B.run n t h he).2 ≤ a.eval (2 ^ (d ^ 4)) n)
    (n : ℕ) (t : TopQuestion d) (h : SmallIndex k n t) :
    let T := (((B.extend hb e).extend e).extend e).solve n t h
    t.Good T.1 ∧ T.2 ≤ (Projection.price (Quartic.Cyclic.price e a)).eval (2 ^ (d ^ 4)) n :=
  ⟨Projection.correct _ (Quartic.Cyclic.correct B hb e) h,
    projection_price _ hd (Quartic.Cyclic.priced hd B hb e hp) h⟩

theorem uniform (c : Rules) (a : Monomial) (e l w : ℕ) :
    ∃ i j : ℕ, ∀ (d : ℕ) (hd : 5 ≤ d) (A : Ordinary.Exact.Solver c d)
      (B : OrdinaryProjection d c.index) (hb : B.Correct),
      A.Correct →
      (∀ m (F : Frame m) he (f : ∀ z : F.Request c, z.val.Reply),
        Query.Within (fun z => z.val.measure) f (A.expand m F he)
          ⟨c.prices.work.eval (2 ^ (d ^ 4)) m.measure,
           c.prices.calls.eval (2 ^ (d ^ 2)) m.measure,
           c.prices.bits.eval (2 ^ (d ^ 2)) m.measure⟩) →
      (∀ n t h he, (B.run n t h he).2 ≤ a.eval (2 ^ (d ^ 4)) n) →
      ∀ x : Faithful.Input d,
        let T := ((B.extend hb l).extend l).extend l
        let S := Quartic.Exact.services hd (terminal hd) A e (Quartic.Cyclic.price l a) T
        let r := S.solve hd w x
        x.Good r.answer ∧ (r.answer = none ↔ ¬ ∃ g, g ∈ x.quotientTarget) ∧
        r.tree.cost ≤ 2 ^ (i * d ^ 4) * (x.degree + 2) ^ j := by
  obtain ⟨i, j, h⟩ := Quartic.Exact.intersection c a e l w
  refine ⟨i, j, ?_⟩
  intro d hd A B hb ha hpa hpb x
  obtain ⟨hx, he, _, _, hfee⟩ := h d hd (terminal hd) A B hb ha hpa hpb x
  exact ⟨hx, he, by simpa only [Quartic.Cyclic.projection, QuarticBudget, Nat.one_mul] using hfee⟩

#print axioms first
#print axioms second
#print axioms projected
#print axioms uniform
#print axioms GI.Quartic.Exact.firstBody_correct
#print axioms GI.Quartic.Exact.perform_priced
#print axioms GI.Quartic.Exact.whole_priced
#print axioms GI.Quartic.Exact.intersection
#print axioms GI.Quartic.Cyclic.correct
#print axioms GI.Quartic.Cyclic.priced

end GI.Verification.QuarticExactAudit
