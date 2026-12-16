import GITheory.FPT.Classification
import Isomorphism.Quartic.Model.Reduced.Starts

namespace GI.Verification.QuarticStartsAudit

open GI.Quartic.Model.Reduced.Installed

theorem reduced (main : GI.CFSG.Factors) (B : StartRoutines)
    (h : StartsReady main B) : UniformFPTGI :=
  fpt_of_starts main B h

#print axioms rows_of_starts
#print axioms reduced

end GI.Verification.QuarticStartsAudit
