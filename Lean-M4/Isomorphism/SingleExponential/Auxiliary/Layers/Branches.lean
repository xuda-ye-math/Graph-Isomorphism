import Isomorphism.SingleExponential.Auxiliary.Layers.First
import Isomorphism.SingleExponential.Auxiliary.Layers.Obstruct
import Isomorphism.SingleExponential.Auxiliary.Layers.Process

/-!
# The two remaining semisimple comparisons

The residue branch has already excluded a universal answer and
individual failures. The higher branch comes with a proof of
semisimplicity and full coverage at the preceding level.
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Layers GI.Auxiliary.SingleExponential.Forest
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.Common.Regular
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
attribute [local instance] GI.Auxiliary.Projection.Common.finite

variable {c : ℕ} (S : SmallTable.Solver) (hc : 2 ≤ c)
    (a : Residual c) (b : CleanLayer c)

def branches : Tests c where
  base := a.run S hc
  higher := b.run

theorem branches_render (ha : a.Renders) (hb : b.Renders) :
    (branches S hc a b).Renders where
  base h := a.report S hc ha h
  higher h _ hj lt v := b.report hb h hj lt v

theorem branches_physical (ha : a.Renders) (hb : b.Renders) :
    Physical (branches S hc a b).process.solver :=
  (branches S hc a b).physical (branches_render S hc a b ha hb)

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
