import GITheory.FPT.Classification
import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Principal.Leaves

/-!
# The installed vector algorithm from the two shared table routines
-/

noncomputable section

namespace GI.Quartic.Model.Reduced.Installed

open GI.RAM GI.Quartic.OrdinaryRAM GI.Quartic.Large.Linear.Jobs
open GI.Faithful.Ordinary.Frame.Quartic
open GI.Faithful.Ordinary.Frame.Quartic.Model (plan width budgetGrants)
open GI.Quartic.Model.Installed (localPlan)
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal

variable (main : GI.CFSG.Factors)

open VectorRAM.Endgame
open GI.RAM.First.Quartic.Inflation.Affine.Terminal

theorem vector_of_render (compute : GI.Quartic.TableRAM.Lifted.Computes)
    (render : RelativeRenders) : ScriptFor main .vector :=
  vector_of_linear main compute (Screen.linear_of_render (Screen.Grid.computes main compute) render)

end GI.Quartic.Model.Reduced.Installed

