import GITheory.FPT.Classification
import GIReduce.Bound.Quartic.Exact.Funding.Solver
import GIReduce.Bound.Quartic.Exact.Model

/-!
# A single pair of passes for all admissible degrees

The private call rates can depend on the degree. The public plan
and both exponents in the bound are fixed before choosing the
degree, frame selector or input.
-/

noncomputable section

namespace GI.Quartic.Exact.Funding

open GI.Bound GI.Faithful GI.Faithful.Ordinary
open GI.Faithful.Ordinary.Frame.Quartic.Model (rules)

variable (base : Frame.Raised.Plan) (k : ℕ) (find w b : Monomial) (r : Tables.Rates)
    (main : GI.CFSG.Factors) (c : ℕ → Monomial)
    (A : Actions base k find w r c) (capped : Capped b c) (e : ℕ)

def services (d : ℕ) (hd : 5 ≤ d) (pick : Choose d) :
    Services (Exact.Model.plan (fixed base k find w b r) k e) d :=
  assembled hd pick (solver base k find w b r main (c d) hd (A d hd)) main e

theorem correct (d : ℕ) (hd : 5 ≤ d) (pick : Choose d) :
    (services base k find w b r main c A e d hd pick).Correct :=
  assembled_correct hd pick _ main e (solver_correct base k find w b r main (c d) hd (A d hd))

include capped in
theorem priced (d : ℕ) (hd : 5 ≤ d) (pick : Choose d) :
    (services base k find w b r main c A e d hd pick).Priced :=
  assembled_priced hd pick _ main e
    (solver_priced base k find w b r main (c d) hd (A d hd) (capped d hd))

theorem charged (operation direct : ℕ) :
    let p := Exact.Model.plan (fixed base k find w b r) k operation
    ∃ a l : ℕ, ∀ (main : GI.CFSG.Factors) (c : ℕ → Monomial)
      (A : Actions base k find w r c), Capped b c →
      ∀ d (hd : 5 ≤ d) (pick : Choose d) (x : Faithful.Input d),
        let result := (services base k find w b r main c A operation d hd pick).solve hd direct x
        x.Good result.answer ∧ (result.answer = none ↔ ¬ ∃ g, g ∈ x.quotientTarget) ∧
        result.tree.degree = x.degree ∧
        result.tree.Branches (requestScale d) p.price.calls.param p.price.calls.size ∧
        result.tree.cost ≤ QuarticBudget 1 a l x.degree d := by
  obtain ⟨a,l,h⟩ := from_solver (rules (fixed base k find w b r) k) operation direct
  refine ⟨a,l,?_⟩
  intro models costs acts hc d hd pick x
  exact h d hd pick _ models (solver_correct base k find w b r models (costs d) hd (acts d hd))
    (solver_priced base k find w b r models (costs d) hd (acts d hd) (hc d hd)) x

end GI.Quartic.Exact.Funding
