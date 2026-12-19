import GITheory.FPT.Classification
import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Dispatch.Linear

/-!
# Uniform projected execution, with the principal continuation still exposed
-/

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

namespace GI.Verification.QuarticVectorTableAudit

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

open GI.Quartic.Model.Reduced.Installed
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame

theorem remaining (main : GI.CFSG.Factors)
    (compute : GI.Quartic.TableRAM.Lifted.Computes)
    (linear : Screen.LinearStage (Scene.setup (main := main))) :
    ScriptFor main .vector :=
  vector_of_linear main compute linear

#print axioms Screen.Grid.run
#print axioms Screen.Grid.computes
#print axioms Screen.Grid.seed
#print axioms remaining

end GI.Verification.QuarticVectorTableAudit
