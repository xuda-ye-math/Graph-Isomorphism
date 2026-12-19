import GITheory.FPT.Classification
import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Cycle.Installed

/-!
# Verifying the executable core and its installed use
-/

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

namespace GI.Verification.QuarticVectorCoreAudit

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

open GI.Quartic.Model.Reduced.Installed
open GI.Quartic.Large.Linear.Jobs

theorem step : VectorRAM.Core.Round := VectorRAM.Core.round
theorem search : VectorRAM.Core.Program := VectorRAM.Core.program

theorem remaining (main : GI.CFSG.Factors)
    (large : VectorRAM.Endgame.Overflow main) : ScriptFor main .vector :=
  vector_of_large_terminal main large

#print axioms step
#print axioms search
#print axioms remaining

end GI.Verification.QuarticVectorCoreAudit
