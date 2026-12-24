import GIReduce.Bound.Enumeration.Ordinary.Cells
import GIReduce.Bound.Enumeration.Ordinary.Controller
import GITheory.FPT.Classification
import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Installed
import Isomorphism.First.Quartic.Ordinary.Provenance.Closure
import Isomorphism.First.Quartic.Ordinary.Residual.LayerProgram

/-!
# Physical layer execution at the installed jobs

The original root is clear. Every ordinary step preserves its lifts, and
the six types of auxiliary transition preserve the corresponding masked
layouts. The complete reachability argument thus applies before choosing
the program, with no additional hypothesis on input lifts or on the path.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Model.Installed

open GI.Bound GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular

variable (base : Raised.Plan) (k : ℕ) (main : GI.CFSG.Factors) (op : ℕ)

theorem clipped :
    Components.clipped base k main Relative.corePrice (work op) (rates op) (calls op)
      (sources base k main op) :=
  Components.clipped_of_auxiliary base k main Relative.corePrice (work op) (rates op) (calls op)
    (sources base k main op) (fun _ _ a => auxiliary_step base k main op a)

theorem layer (m : ℕ) :
    ∃ l : Routine, ∀ d (hd : 5 ≤ d) (a : Invocation (install main (sources base 0 main op) d hd))
      (N : ℕ), a.credit ≤ N → ∀ y, a.visited y → ∀ C : Controller, C.layers = l →
        (a.site y).VisibleLayers m visibleFormat C N :=
  Components.layerProgram base main Relative.corePrice (work op) (rates op) (calls op)
    (sources base 0 main op) (clipped base 0 main op) m

end GI.Quartic.Model.Installed
