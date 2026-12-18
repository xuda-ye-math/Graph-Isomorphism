import GITheory.FPT.Classification
import GIReduce.Bound.Quartic.Exact.Model

/-!
# Concrete two-pass driver audit

The remaining structural data are the active linear and orbit actions.
Use the actual terminal construction. No local projection or exact solver
is supplied to these statements.
-/

namespace GI.Verification.QuarticModelAudit

open GI.Faithful GI.Faithful.Ordinary GI.Quartic

theorem projection (main : GI.CFSG.Factors) (d k e : ℕ) (hd : 5 ≤ d)
    (n : ℕ) (t : TopQuestion d) (h : SmallIndex k n t) :
    let r := (Quartic.Exact.projection main d k e).solve n t h
    (GeneratorCoset.interpret r.1).solutions = t.left.solutions ∩ t.right.solutions ∧
    (∀ g, r.1 = some g → g.generators.length ≤ t.measure ^ 4) ∧
    r.2 ≤ (Projection.price (Quartic.Exact.layers k e)).eval (2 ^ (d ^ 4)) n := by
  have ha := Projection.correct _ (Quartic.Exact.projection_correct main d k e) h
  exact ⟨ha.1, ha.2, projection_price _ hd (Quartic.Exact.projection_priced main hd k e) h⟩

variable (base : Frame.Raised.Plan) (k e w : ℕ)

theorem step (main : GI.CFSG.Factors) (d : ℕ) (hd : 5 ≤ d)
    (A : Frame.Quartic.Active (Frame.Quartic.Model.plan base k)
      (Frame.Quartic.Model.width base k) hd k)
    (x : Faithful.Input d) (f : Children x) :
    let p := Quartic.Exact.Model.plan base k e
    let D := (Quartic.Exact.Model.expansion base k main hd A (terminal hd) e).driver w hd
    ((D.step x).requests f).length ≤ (2 ^ (d ^ 2)) ^ p.price.calls.param *
      (x.degree + 2) ^ p.price.calls.size ∧
    (D.step x).localCost f ≤ (2 ^ (d ^ 4)) ^ power p w *
      (x.degree + 2) ^ (max p.price.work.size p.branch + 1) ∧
    ∀ z ∈ (D.step x).requests f, 1 < x.degree ∧ 2 ^ (d ^ 2) < x.degree + 2 ∧
      z.val.degree ^ 4 ≤ x.degree ^ 3 := by
  have hp := Quartic.Exact.Model.expansion_priced base k main hd A (terminal hd) e
  obtain ⟨hn, hw, hg⟩ := Expansion.stepPrice _ w hd hp x f
  exact ⟨hn, hw, fun z hz => recurse_iff.mp (hg z hz)⟩

theorem uniform :
    ∃ a b : ℕ, ∀ (main : GI.CFSG.Factors) (d : ℕ) (hd : 5 ≤ d)
      (A : Frame.Quartic.Active (Frame.Quartic.Model.plan base k)
        (Frame.Quartic.Model.width base k) hd k) (x : Faithful.Input d),
      let r := (Quartic.Exact.Model.services base k main hd A (terminal hd) e).solve hd w x
      (GeneratorCoset.interpret r.answer).solutions = x.left.solutions ∩ x.right.solutions ∧
      (∀ g, r.answer = some g → g.generators.length ≤ x.degree ^ 2) ∧
      (r.answer = none ↔ ¬ ∃ g, g ∈ x.quotientTarget) ∧
      r.tree.cost ≤ 2 ^ (a * d ^ 4) * (x.degree + 2) ^ b := by
  obtain ⟨a, b, h⟩ := Quartic.Exact.Model.charged base k e w
  refine ⟨a, b, ?_⟩
  intro main d hd A x
  obtain ⟨hx, hn, _, _, hw⟩ := h main d hd A (terminal hd) x
  rw [QuarticBudget, Nat.one_mul] at hw
  exact ⟨hx.1, hx.2, hn, hw⟩

#print axioms projection
#print axioms step
#print axioms uniform
#print axioms GI.Quartic.Exact.from_solver
#print axioms GI.Quartic.Exact.Model.expansion_correct
#print axioms GI.Quartic.Exact.Model.expansion_priced
#print axioms GI.Quartic.Exact.Model.charged

end GI.Verification.QuarticModelAudit
