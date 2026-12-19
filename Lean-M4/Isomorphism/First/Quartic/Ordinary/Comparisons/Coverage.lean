import GIReduce.Bound.Enumeration.Ordinary.Cells
import Isomorphism.First.Quartic.Ordinary.Comparisons.ExpandedCost
import Isomorphism.First.Quartic.Ordinary.Comparisons.Late
import Isomorphism.First.Quartic.Ordinary.Residual.Invocation

/-!
# Coverage for both late plans at an installed site

At this site the comparison is the canonical expanded comparison.
The grant and the edge map always belong to the original ticket.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Invocation

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open Regular.Comparison

variable {d e k : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    (a : Invocation U) (y : Mixed.Ticket a.R e)

set_option maxHeartbeats 750000 in
theorem lateCovers (x : Late (a.site y)) : x.plan.Covers := by
  change x.initial.Pays a.f
  exact GI.Faithful.Ordinary.Frame.Quartic.comparison_pays (a.site y).go U.S (U.h.late a.j) (Core.sends U.h.paths y a.X)
    x.he x.entry x.scope x.w a.f

end GI.Quartic.OrdinaryRAM.Invocation
