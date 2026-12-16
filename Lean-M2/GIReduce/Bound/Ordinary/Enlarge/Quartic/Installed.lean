import GITheory.FPT.Classification
import GIReduce.Bound.Ordinary.Enlarge.Quartic.Complete
import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Pack

/-!
# The installed ordinary solver

The visible table service fixes the only degree-dependent component
of the local tariff. The public cost, request and packet exponents
are independent of the degree. No procedure on a reached frame or
a vector cover is supplied to the solver.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic.Model

open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open GI.Quartic.Exact

variable (base : Raised.Plan) (k : ℕ) (main : GI.CFSG.Factors) (op : ℕ)

private theorem rowUniform (op a : ℕ) {d : ℕ} (hd : 5 ≤ d) :
    AffineSolve.Uniform d (Row.rates op a d) (Row.rates op a 5)
      (Row.work op a) (Row.calls op a) :=
  ⟨rfl,rfl,fun _ h => Row.work_le op a hd h,fun _ h => Row.calls_le op a hd h⟩

def installed :
    Funding.Actions base k Relative.corePrice
      (Threshold.work (Row.base op) (Row.time op) (Row.count op))
      (AffineSolve.rates (Row.base op)) (tableCalls (Row.publicRates op)) :=
  tableActions base k main (Row.publicRates op) (Row.base op) (Row.time op) (Row.count op)
    (fun _ hd => Row.provider op hd) (fun _ hd => rowUniform op (Row.power op) hd)

theorem capped :
    Funding.Capped (AffineSolve.cap (Row.count op)) (tableCalls (Row.publicRates op)) :=
  tableCapped (Row.publicRates op) (Row.base op) (Row.time op) (Row.count op)
    (fun _ hd => rowUniform op (Row.power op) hd)

def publicPlan :=
  Funding.fixed base k Relative.corePrice
    (Threshold.work (Row.base op) (Row.time op) (Row.count op))
    (AffineSolve.cap (Row.count op)) (AffineSolve.rates (Row.base op))

variable {d : ℕ} (hd : 5 ≤ d)

def ordinary : Ordinary.Exact.Solver (rules (publicPlan base k op) k) d :=
  Funding.solver base k Relative.corePrice
    (Threshold.work (Row.base op) (Row.time op) (Row.count op))
    (AffineSolve.cap (Row.count op)) (AffineSolve.rates (Row.base op))
    main (tableCalls (Row.publicRates op) d) hd (installed base k main op d hd)

theorem ordinary_correct : (ordinary base k main op hd).Correct :=
  Funding.solver_correct _ _ _ _ _ _ _ _ _ _

theorem ordinary_priced : GI.Quartic.Exact.Priced (ordinary base k main op hd) :=
  Funding.solver_priced _ _ _ _ _ _ _ _ _ _ (capped op d hd)

end GI.Faithful.Ordinary.Frame.Quartic.Model
