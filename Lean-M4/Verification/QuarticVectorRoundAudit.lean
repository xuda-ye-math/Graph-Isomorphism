import GITheory.FPT.Classification
import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Ordered.Step
import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Terminal.Relations

/-!
# Checking the two independent remaining vector procedures
-/

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

namespace GI.Verification.QuarticVectorRoundAudit

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

open GI.Quartic.Model.Reduced.Installed
open GI.Quartic.Large.Linear.Jobs

theorem seed : VectorRAM.Core.Initializes := VectorRAM.Core.initializes

theorem walk (step : VectorRAM.Core.Round) : VectorRAM.Core.Program :=
  VectorRAM.Core.of_round step

theorem remaining (main : GI.CFSG.Factors)
    (step : VectorRAM.Core.Round) (large : VectorRAM.Endgame.Overflow main) :
    ScriptFor main .vector :=
  vector_of_round main step large

#print axioms seed
#print axioms walk
#print axioms VectorRAM.Endgame.Input.relations
#print axioms remaining

end GI.Verification.QuarticVectorRoundAudit
