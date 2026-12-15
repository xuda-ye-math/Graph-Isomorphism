import GIReduce.Bound.Quartic.Driver.Actual
import GIReduce.Bound.Quartic.Driver.Trace

/-!
# Independent statements for the charged quartic driver

These checks expose the two exponents, test the actual threshold on
every issued edge, and distinguish repeated accepted and rejected
questions. The services here are local structural and projection data.
-/

namespace GI.Verification.QuarticDriverAudit

open GI.Quartic GI.Faithful

variable {p : Parameters} {d : ℕ}

theorem every_reply (S : Expansion p d) (e : ℕ) (hd : 5 ≤ d) (h : S.Priced)
    (x : Faithful.Input d) (f : Children x) :
    let q := (S.driver e hd).step x
    (q.requests f).length ≤ (2 ^ (d ^ 2)) ^ p.price.calls.param *
      (x.degree + 2) ^ p.price.calls.size ∧
    q.localCost f ≤ (2 ^ (d ^ 4)) ^ power p e *
      (x.degree + 2) ^ (max p.price.work.size p.branch + 1) ∧
    ∀ z ∈ q.requests f, 1 < x.degree ∧ 2 ^ (d ^ 2) < x.degree + 2 ∧
      z.val.degree ^ 4 ≤ x.degree ^ 3 ∧ z.val.degree < x.degree ∧
      z.val.measure ≤ (z.val.degree + 2) ^ 5 := by
  obtain ⟨hc, hw, hg⟩ := S.stepPrice e hd h x f
  refine ⟨hc, hw, fun z hz => ?_⟩
  obtain ⟨hs, hp, hv⟩ := recurse_iff.mp (hg z hz)
  exact ⟨hs, hp, hv, recursive_lt (hg z hz), z.val.toInternal.compressed_size z.val.compact⟩

theorem small (S : Expansion p d) (e : ℕ) (hd : 5 ≤ d) (x : Faithful.Input d)
    (hp : x.degree + 2 ≤ 2 ^ (d ^ 2)) :
    let r := (S.driver e hd).solve x
    x.Good r.answer ∧ x.payload.encode.length + (x.encodeReply r.answer).length ≤ r.tree.cost ∧
      r.tree.cost ≤ (2 ^ (d ^ 4)) ^ power p e := by
  dsimp only
  rw [(S.solve_small e hd x hp).1, (S.solve_small e hd x hp).2]
  exact ⟨Quartic.Window.solve_correct e x, (Quartic.Window.paid e x).1,
    direct_fee e hd x (small_limit (.inr hp) _ _)⟩

/-- Interleave a rejected proposal with two occurrences of an accepted
one and charge the rejected proposal twice, once at each position. -/
theorem repeated (e : ℕ) (hd : 5 ≤ d) (x : Faithful.Input d) (y z : Proposal p x)
    (hy : route (2 ^ (d ^ 2)) x.degree y.val.degree = .recurse)
    (hz : route (2 ^ (d ^ 2)) x.degree z.val.degree = .direct) (f : Children x) :
    let q : Plan p x := .ask y fun _ => .ask z fun _ => .ask y fun _ => .ask z fun _ => .done none
    let u := q.substitute (handle e hd x)
    (u.requests f).map Subtype.val = [y.val, y.val] ∧
      u.localCost f = (Quartic.Window.solve e z.val).2 + (Quartic.Window.solve e z.val).2 := by
  change route (requestScale d) x.degree y.val.degree = .recurse at hy
  change route (requestScale d) x.degree z.val.degree = .direct at hz
  dsimp only
  rw [Query.requests_substitute, Query.localCost_substitute]
  simp [Query.requests, Query.localCost, handle_requests, handle_fee, retain, fallbackFee, hy, hz]

theorem projection_exits (hd : 5 ≤ d) (j : Internal d) (r : Request p j)
    (f : ∀ y, ProposedReply p j y) (z : GeneratorCoset r.val.Top) :
    (Quartic.diagonal hd j r none).requests f = [] ∧
    (Quartic.diagonal hd j r (some z)).requests f = [child hd j r z] ∧
    (child hd j r z).val = r.val.diagonalInput r.val.computed z ∧
    (child hd j r z).val.degree = 2 * r.val.q * (r.val.B.degree + 1) ∧
    (child hd j r z).val.measure ≤ (max j.measure r.val.measure) ^ 15 :=
  ⟨rfl, rfl, rfl, child_degree _ _ _ _, child_bits _ _ _ _⟩

theorem uniform (p : Parameters) (e : ℕ) :
    ∃ a b : ℕ, ∀ (d : ℕ) (hd : 5 ≤ d) (S : Quartic.Services p d),
      S.cut.Correct → S.ordinary.Correct → S.projection.Correct →
      S.cut.Priced → S.ordinary.Priced →
      (∀ n t h, (S.projection.run n t h).2 ≤ p.layers.eval (2 ^ (d ^ 4)) n) →
      ∀ (x : Faithful.Input d),
        let r := S.solve hd e x
        (GeneratorCoset.interpret r.answer).solutions = x.left.solutions ∩ x.right.solutions ∧
        (∀ g, r.answer = some g → g.generators.length ≤ x.degree ^ 2) ∧
        (r.answer = none ↔ ¬ ∃ g, g ∈ x.quotientTarget) ∧
        r.tree.degree = x.degree ∧
        r.tree.Branches (2 ^ (d ^ 2)) p.price.calls.param p.price.calls.size ∧
        r.tree.cost ≤ 2 ^ (a * d ^ 4) * (x.degree + 2) ^ b := by
  refine ⟨power p e, p.b, ?_⟩
  intro d hd S hc ho hs hpc hpo hps x
  have hp : S.Priced := ⟨hpc, hpo, hps⟩
  have h := S.correct hd e ⟨hc, ho, hs⟩ x
  exact ⟨h.1, h.2, x.none_iff _ h, (((S.passes hd).expansion hd).driver e hd).degree_eq x,
    S.branches hd e hs hp x, by simpa only [QuarticBudget, Nat.one_mul] using S.cost hd e hs hp x⟩

#print axioms every_reply
#print axioms small
#print axioms repeated
#print axioms projection_exits
#print axioms uniform
#print axioms GI.Quartic.within_substitute
#print axioms GI.Quartic.total_work
#print axioms GI.Quartic.Expansion.solve_large
#print axioms GI.Quartic.Expansion.stack
#print axioms GI.Quartic.Passes.requests
#print axioms GI.Quartic.Passes.localCost
#print axioms GI.Quartic.TrivialTop.calls_le
#print axioms GI.Quartic.faithful_of_pass

end GI.Verification.QuarticDriverAudit
