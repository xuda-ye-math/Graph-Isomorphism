import GITheory.FPT.Classification
import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Principal.Installed

/-!
# The complete principal branch and the remaining common table interfaces
-/

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

namespace GI.Verification.QuarticVectorPrincipalAudit

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

open GI.Quartic.Model.Reduced.Installed
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame
open GI.RAM.First.Quartic.Inflation.Affine.Terminal

theorem remaining (main : GI.CFSG.Factors)
    (compute : GI.Quartic.TableRAM.Lifted.Computes)
    (render : RelativeRenders) : ScriptFor main .vector := by
  apply vector_of_render main compute
  intro α Γ d z w
  exact render z ⟨w.degree, w.scale, w.data, w.survey, w.left, w.right, w.weight⟩

#print axioms Screen.Known.grid
#print axioms Screen.Board.submit_eq
#print axioms Screen.leaves
#print axioms Screen.linear_of_render
#print axioms remaining

end GI.Verification.QuarticVectorPrincipalAudit
