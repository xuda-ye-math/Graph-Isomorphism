import GITheory.FPT.Classification
import Isomorphism.Quartic.Model.Reduced.Remaining

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

namespace GI.Verification.QuarticRemainingAudit

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

open GI.Quartic.Model.Reduced.Installed

theorem reduced (main : GI.CFSG.Factors) (B : Routines)
    (h : Remaining main B) : UniformEnumerationGI :=
  enumeration_of_remaining main B h

#print axioms reduced

end GI.Verification.QuarticRemainingAudit
