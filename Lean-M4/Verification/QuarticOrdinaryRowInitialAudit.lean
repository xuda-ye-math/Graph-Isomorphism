import Isomorphism.First.Quartic.Ordinary.RowInitial.First

/-!
# Exact input boundary of the first comparison

Only a common implementation of the installed table algorithm is
passed to the constructor. Its cost is already part of the replay
estimate. There is no assumption about an external row oracle.
-/

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

namespace GI.Verification.QuarticOrdinaryRowInitialAudit

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

open GI.RAM GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Quartic
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.Quartic.OrdinaryRAM.Regular.Comparison

theorem first (t : Raised.Plan) (T : ∀ d, 5 ≤ d → Tables.Reduction t.rates d)
    (compute : GI.Quartic.TableRAM.EnumerationComputes T) (m : ℕ) (layer : Routine) :
    ∃ r : Routine, ∀ {d e k N : ℕ} {hd : 5 ≤ d} {U : Installation t e hd k}
      (a : Invocation U) (y : Mixed.Ticket a.R e) (c : Controller),
      U.S.tables = T d hd → c.layers = layer → a.credit ≤ N → FrameTable.Pointwise y.frame →
      (a.site y).VisibleLayers m visibleFormat c N →
      ∀ w, Remaining.rows w ∈ (a.site y).path →
        Start (Early.plan (a.site y) w) r m (c.layers.fee N) N :=
  Initial.first (t := t) compute m layer

#print axioms first

end GI.Verification.QuarticOrdinaryRowInitialAudit
