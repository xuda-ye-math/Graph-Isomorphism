import GITheory.FPT.Classification
import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Dispatch.Installed

/-!
# The recursive affine interpreter and the installed simple-stage boundary
-/

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

namespace GI.Verification.QuarticVectorTraversalAudit

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

open GI.Quartic.Model.Reduced.Installed
open GI.Quartic.Large.Linear.Jobs.VectorRAM
open Endgame

theorem remaining (main : GI.CFSG.Factors)
    (leaf : Screen.Executes (Scene.setup (main := main))) :
    ScriptFor main .vector :=
  vector_of_simple main leaf

#print axioms Traversal.Node.visit
#print axioms Traversal.solve
#print axioms Screen.overflow
#print axioms remaining

end GI.Verification.QuarticVectorTraversalAudit
