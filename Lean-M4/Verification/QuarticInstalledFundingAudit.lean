import GITheory.FPT.Classification
import Isomorphism.Quartic.Model.Budgeted.Installed
import Isomorphism.First.Enumeration.Paid
import GIReduce.Bound.Enumeration.Ordinary.Rates

/-!
# Check the installed rates and hard visit accounting

The charge is added once. Reply values and the ordered requests
survive the change in the proof of the request bound.
-/

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

namespace GI.Quartic.Model.Installed.Audit

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

open GI.Faithful GI.Faithful.Ordinary GI.Vector.Homogeneous
open GI.Faithful.Ordinary.Frame.Enumeration.Model (publicPlan rules capped plan)
open GI.Enumeration.Exact.Funding (prepaid prefund original prelabel)
open GI.Quartic.OrdinaryRAM (actions)

theorem hard_trace {p : Rules} {d : ℕ} {hd : 5 ≤ d}
    (A : Ordinary.Exact.Residual p d hd) (j : Internal d) (F : Frame j)
    (he : F.Exact) (hh : F.Hard hd (prepaid p))
    (f : ∀ z : F.Request (prepaid p), z.val.Reply) :
    let u := A.expand j F he (original F hh)
    let v := (prefund A).expand j F he hh
    let g := fun z => f (prelabel F z)
    v.run f = u.run g ∧ v.localCost f = u.localCost g + GI.Enumeration.workScale d ∧
      (v.requests f).map Subtype.val = (u.requests g).map Subtype.val := by
  let u := A.expand j F he (original F hh)
  refine ⟨Query.reindex_run (prelabel F) f u, GI.Enumeration.Exact.Funding.prefund_cost F A he hh f, ?_⟩
  exact (congrArg (List.map Subtype.val) (Query.reindex_requests (prelabel F) f u)).trans
    (List.map_map (f := prelabel F) (g := Subtype.val))

variable (base : Frame.Raised.Plan) (k : ℕ) (main : GI.CFSG.Factors)
    (op : ℕ)

private theorem fixed_fields (p : Rules) (e : ℕ) :
    let a := (prepaid p).withLinear e
    let b := p.withLinear e
    a.prices.bits = b.prices.bits ∧ a.prices.calls = b.prices.calls ∧
      a.ambient = b.ambient ∧ a.base = b.base ∧ a.index = b.index :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem unchanged :
    let a := GI.Enumeration.Paid.rules base k Relative.corePrice (work op) (bound op) (rates op)
    let b := rules (publicPlan base k op) k
    a.prices.bits = b.prices.bits ∧ a.prices.calls = b.prices.calls ∧
      a.ambient = b.ambient ∧ a.base = b.base ∧ a.index = b.index :=
  fixed_fields (plan (publicPlan base k op) k).rules.aggregate
    (plan (publicPlan base k op) k).rates.operation

theorem paid (d : ℕ) (hd : 5 ≤ d) :
    let S := GI.Enumeration.Paid.solvers base k Relative.corePrice (work op) (bound op)
      (rates op) main (calls op) (actions (sources base k main op)) d hd
    S.Correct ∧ GI.Enumeration.Exact.Priced S :=
  ⟨GI.Enumeration.Paid.correct base k Relative.corePrice (work op) (bound op)
    (rates op) main (calls op) (actions (sources base k main op)) d hd,
    GI.Enumeration.Paid.priced base k Relative.corePrice (work op) (bound op)
    (rates op) main (calls op) (actions (sources base k main op)) (capped op) d hd⟩

#print axioms hard_trace
#print axioms unchanged
#print axioms paid
#print axioms sources
#print axioms actions_eq
#print axioms capped

end GI.Quartic.Model.Installed.Audit
