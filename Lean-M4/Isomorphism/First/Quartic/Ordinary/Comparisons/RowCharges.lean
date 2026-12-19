import GIReduce.Bound.Enumeration.Ordinary.Cells
import Isomorphism.First.Quartic.Ordinary.Comparisons.Coverage
import Isomorphism.First.Quartic.Ordinary.Comparisons.Combine

/-!
# Row charges at every installed site

The early initializer has no child. For each direct or copied late
plan, the canonical supplier already pays every visit it issues.
The two remaining passes are covered by the general exit lemma.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Invocation

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open Regular.Comparison

variable {d e k : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}

theorem rowCharges (a : Invocation U) (y : Mixed.Ticket a.R e) :
    (a.site y).RowCharges :=
  charges (fun w _ => a.lateCovers y (Late.direct (a.site y) w))
    (fun z w _ => a.lateCovers y (Late.copy (a.site y) z w))

end GI.Quartic.OrdinaryRAM.Invocation
