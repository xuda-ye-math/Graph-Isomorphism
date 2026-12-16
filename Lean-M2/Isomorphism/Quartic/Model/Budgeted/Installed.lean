import GITheory.FPT.Classification
import GIReduce.Bound.Ordinary.Enlarge.Quartic.Installed
import Isomorphism.First.Quartic.Ordinary.Residual.Funded

/-!
# Root data for the installed table solver

Keep the prepared inputs until the physical program and its local
specifications have been constructed. Immediately passing to active
actions would erase the root records used to identify the subsequent
calls and their payloads.
-/

noncomputable section

namespace GI.Quartic.Model.Installed

open GI.Bound GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Quartic
open GI.Faithful.Ordinary.Frame.Quartic.Model
  (core bounds enough budgetGrants tableCalls installed)
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open GI.Quartic.OrdinaryRAM (Sources actions)
open GI.Quartic.OrdinaryRAM.Components (tariff)

variable (base : Raised.Plan) (k : ℕ) (main : GI.CFSG.Factors) (op : ℕ)

abbrev work := Threshold.work (Row.base op) (Row.time op) (Row.count op)
abbrev bound := AffineSolve.cap (Row.count op)
abbrev rates := AffineSolve.rates (Row.base op)
abbrev calls := tableCalls (Row.publicRates op)
abbrev localPlan := tariff base k Relative.corePrice (work op) (rates op) (calls op)

private theorem uniformRows {d : ℕ} (hd : 5 ≤ d) :
    AffineSolve.Uniform d (Row.publicRates op d) (Row.base op)
      (Row.time op) (Row.count op) :=
  ⟨rfl,rfl,fun _ h => Row.work_le op (Row.power op) hd h,
    fun _ h => Row.calls_le op (Row.power op) hd h⟩

def sources : Sources (localPlan base k op) k := by
  intro d hd j R _ _
  let b := localPlan base k op d
  let S := core b k main hd
  let g := budgetGrants base k Relative.corePrice (work op) (calls op d) (rates op) j
  exact Prepared.inputs S (bounds b k) (enough b k) g
    (Prepared.withTables S (bounds b k) (enough b k) g (Row.provider op hd)
      (uniformRows op hd))

/-- The active actions are precisely those of the original solver. -/
theorem actions_eq :
    actions (sources base k main op) = installed base k main op := rfl

end GI.Quartic.Model.Installed
