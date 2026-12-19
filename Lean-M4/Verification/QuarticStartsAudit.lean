import GITheory.FPT.Classification
import Isomorphism.Quartic.Model.Reduced.Starts

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

namespace GI.Verification.QuarticStartsAudit

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

open GI.Quartic.Model.Reduced.Installed

theorem reduced (main : GI.CFSG.Factors) (B : StartRoutines)
    (h : StartsReady main B) : UniformEnumerationGI :=
  enumeration_of_starts main B h

#print axioms rows_of_starts
#print axioms reduced

end GI.Verification.QuarticStartsAudit
