import GIReduce.Bound.Enumeration.Ordinary.Cells
import GITheory.FPT.Classification
import Isomorphism.First.Quartic.Ordinary.Residual.Priced
import Isomorphism.First.Quartic.Ordinary.LayerAffine.Program
import Isomorphism.First.Quartic.Ordinary.LayerBuild.Program
import Isomorphism.First.Quartic.Ordinary.LayerBuild.Two

/-!
# A concrete replay of the affine layers at the installed index

The index zero constrains only the small service. The reduction of a
large vector space still uses all the module cuts, routed leaf calls
and chronological reply segments of the general traversal.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Components

open GI.Faithful.Ordinary.Frame GI.Quartic.OrdinaryRAM.Regular.Layers

theorem affine_replay (base : Raised.Plan) (main : GI.CFSG.Factors) :
    Affine.Replay (affine base 0 main) (priced base 0 main) :=
  Affine.replay (Affine.Build.program _ _ Affine.Build.two)

end GI.Quartic.OrdinaryRAM.Components
