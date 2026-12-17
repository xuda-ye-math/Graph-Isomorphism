import GITheory.FPT.Classification
import GIReduce.Bound.Ordinary.Enlarge.Quartic.Effective
import GIReduce.Bound.Ordinary.Enlarge.Quartic.TerminalTable
import GIReduce.Bound.Quartic.Exact.Funding.Solver

/-!
# Active ordinary equations from visible tables

The computed split search, synchronized preliminary attachment and
both terminal branches are installed at every exact frame. All
prices except the local call count are independent of the degree.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Bound GI.Tables GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {r r₀ : Rates} {hd : 5 ≤ d} {q : Rules} {w₀ c₀ : Monomial}

def Prepared.withTables (S : Core t hd k) (h : Bounds t e (lateTable t) q)
    (ha : 126 ≤ t.a)
    (grant : Reserve.Grants t Relative.corePrice (Threshold.rate t r r₀ w₀ c₀) j)
    (get : MatchProvider r d) (price : AffineSolve.Uniform d r r₀ w₀ c₀) :
    Prepared.Steps R t e hd k Relative.corePrice where
  search := Prepared.algorithm hd
  terminal := Threshold.fromTables S h.paths grant get price
  attach := FullAttachment.actions R S h ha FullAttachment.copies_at_root

namespace Model

open GI.Quartic.Exact.Funding (Actions Capped)

variable (base : Raised.Plan) (k : ℕ) (main : GI.CFSG.Factors)
    (rows : ℕ → Rates) (r₀ : Rates) (w₀ c₀ : Monomial)
    (get : ∀ d, 5 ≤ d → MatchProvider (rows d) d)
    (price : ∀ d, 5 ≤ d → AffineSolve.Uniform d (rows d) r₀ w₀ c₀)

def tableCalls (d : ℕ) := AffineSolve.count (rows d)

include price in
theorem tableCapped :
    Capped (AffineSolve.cap c₀) (tableCalls rows) :=
  fun d hd _ hn => AffineSolve.count_le hd hn (price d hd)

def tableActions :
    Actions base k Relative.corePrice (Threshold.work r₀ w₀ c₀) (AffineSolve.rates r₀)
      (tableCalls rows) := by
  intro d hd
  let b := budgeted base k Relative.corePrice (Threshold.work r₀ w₀ c₀) (tableCalls rows d)
    (AffineSolve.rates r₀)
  let S := core b k main hd
  refine Inputs.active (fun R => fullAttachments R (plan b k) (width b k)) ?_
  intro j R _ _
  let g := budgetGrants base k Relative.corePrice (Threshold.work r₀ w₀ c₀)
    (tableCalls rows d) (AffineSolve.rates r₀) j
  exact Prepared.inputs S (bounds b k) (enough b k) g
    (Prepared.withTables S (bounds b k) (enough b k) g (get d hd) (price d hd))

end Model
end GI.Faithful.Ordinary.Frame.Quartic
