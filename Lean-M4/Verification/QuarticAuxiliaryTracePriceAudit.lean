import GITheory.FPT.Classification
import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Limits.Installed

/-!
# The billing constants precede the graph degree and the invocation
-/

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

namespace GI.Verification.QuarticAuxiliaryTracePriceAudit

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

open GI.Quartic.Model.Reduced.Installed
open GI.Quartic.OrdinaryRAM GI.Quartic.Large.Linear.Jobs

theorem uniform (main : GI.CFSG.Factors) :
    ∃ A b : ℕ, ∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (N : ℕ),
      a.credit ≤ N → ∀ z : a.X.Job, a.reached z → Visible.live z →
        Visible.Within a.P a.f z (a.auxStep z) (A * N^b) :=
  trace_price main

#print axioms uniform

end GI.Verification.QuarticAuxiliaryTracePriceAudit
