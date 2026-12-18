import GITheory.FPT.Classification
import GIReduce.Bound.Ordinary.Enlarge.Quartic.Complete

/-!
# Homogeneous execution and ambient transcript audit

This test supplies only the visible matching service and its uniform
scalar estimates. The search, terminal transport, split attachment and
conversion to ambient short requests are the installed algorithms.
-/

namespace GI.Verification.QuarticHomogeneousAudit

open GI.Bound GI.Tables GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Quartic GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal

variable (base : Raised.Plan) (k : ℕ) (main : GI.CFSG.Factors)
    (rows : ℕ → Rates) (r₀ : Rates) (w₀ c₀ : Monomial)
    (get : ∀ d, 5 ≤ d → MatchProvider (rows d) d)
    (price : ∀ d, 5 ≤ d → AffineSolve.Uniform d (rows d) r₀ w₀ c₀)

theorem transcript (d : ℕ) (hd : 5 ≤ d) :
    let A := Model.tableActions base k main rows r₀ w₀ c₀ get price d hd
    let z := GI.Quartic.Exact.Funding.solver base k Relative.corePrice
      (Threshold.work r₀ w₀ c₀) (AffineSolve.cap c₀) (AffineSolve.rates r₀)
      main (Model.tableCalls rows d) hd A
    z.Correct ∧ GI.Quartic.Exact.Priced z :=
  ⟨GI.Quartic.Exact.Funding.solver_correct _ _ _ _ _ _ _ _ _ _,
    GI.Quartic.Exact.Funding.solver_priced _ _ _ _ _ _ _ _ _ _
      (Model.tableCapped rows r₀ w₀ c₀ price d hd)⟩

#print axioms Prepared.children
#print axioms Prepared.payment
#print axioms Threshold.computed
#print axioms Threshold.empty
#print axioms Threshold.complete
#print axioms Threshold.correct
#print axioms Threshold.priced
#print axioms Threshold.index_bound
#print axioms Threshold.request_large
#print axioms Threshold.fromTables_large
#print axioms FullAttachment.copies_at_root
#print axioms Model.effective
#print axioms Principal.visible
#print axioms Principal.fee
#print axioms Principal.grid_visible
#print axioms Principal.checked_cell
#print axioms Principal.grid_exact
#print axioms Principal.run
#print axioms AffineSolve.vector
#print axioms AffineSolve.count_le
#print axioms GI.Vector.Homogeneous.Terminal.Stage.converted
#print axioms Model.tableActions
#print axioms Model.tableCapped
#print axioms transcript

end GI.Verification.QuarticHomogeneousAudit
