import GITheory.FPT.Classification
import Isomorphism.Quartic.Model.Reduced.Remaining

namespace GI.Verification.QuarticRemainingAudit

open GI.Quartic.Model.Reduced.Installed

theorem reduced (main : GI.CFSG.Factors) (B : Routines)
    (h : Remaining main B) : UniformFPTGI :=
  fpt_of_remaining main B h

#print axioms reduced

end GI.Verification.QuarticRemainingAudit
