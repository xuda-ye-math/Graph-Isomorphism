import GITheory.FPT.Classification
import GIReduce.Bound.Ordinary.Enlarge.Quartic.Installed
import GIReduce.Bound.Quartic.Exact.Funding.Services

/-!
# A fixed public plan for the installed ordinary and affine algorithms

The visible table provider is part of the solver here. The two-pass
interface still takes the frame selector and the simple group models.
Both cost exponents are chosen before those inputs.
-/

namespace GI.Verification.QuarticInstalledAudit

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame.Quartic
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal

variable (base : Frame.Raised.Plan) (k op operation direct : ℕ)

theorem charged :
    let p := GI.Quartic.Exact.Model.plan (Model.publicPlan base k op) k operation
    ∃ a l : ℕ, ∀ (main : GI.CFSG.Factors) d (hd : 5 ≤ d)
      (pick : GI.Quartic.Exact.Choose d) (x : Faithful.Input d),
        let result := (GI.Quartic.Exact.Funding.services base k Relative.corePrice
          (Threshold.work (Row.base op) (Row.time op) (Row.count op))
          (AffineSolve.cap (Row.count op)) (AffineSolve.rates (Row.base op))
          main (Model.tableCalls (Row.publicRates op)) (Model.installed base k main op)
          operation d hd pick).solve hd direct x
        x.Good result.answer ∧ (result.answer = none ↔ ¬ ∃ g, g ∈ x.quotientTarget) ∧
        result.tree.degree = x.degree ∧
        result.tree.Branches (GI.Quartic.requestScale d) p.price.calls.param p.price.calls.size ∧
        result.tree.cost ≤ QuarticBudget 1 a l x.degree d := by
  obtain ⟨a,l,h⟩ := GI.Quartic.Exact.Funding.charged base k Relative.corePrice
    (Threshold.work (Row.base op) (Row.time op) (Row.count op))
    (AffineSolve.cap (Row.count op)) (AffineSolve.rates (Row.base op)) operation direct
  exact ⟨a,l,fun main => h main (Model.tableCalls (Row.publicRates op))
    (Model.installed base k main op) (Model.capped op)⟩

#print axioms Model.installed
#print axioms Model.capped
#print axioms Model.ordinary_correct
#print axioms Model.ordinary_priced
#print axioms charged

end GI.Verification.QuarticInstalledAudit
