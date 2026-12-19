import Isomorphism.First.Quartic.Ordinary.RowDialogue.Result

/-!
# Exact types of the ordinary restoration programs

The two complete arms are chosen before the graph parameters. Their
initial comparisons remain separate obligations. In particular no
external probe, pullback, decoder or polynomial estimate for those
operations appears as an input to the construction.
-/

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

namespace GI.Verification.QuarticOrdinaryRowDialogueAudit

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

open GI.RAM GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Quartic
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.Quartic.OrdinaryRAM.Regular.Comparison
open GI.Quartic.Large.Linear.Engine (Traversal)

theorem scripts (m : ℕ) : Nonempty (LocalScripts m) := local_scripts m

theorem arms (m : ℕ) (t : Raised.Plan) (W : Traversal) (layer first last : Routine) :
    ∃ early late : Routine, ∀ {d e k N : ℕ} {hd : 5 ≤ d} {U : Installation t e hd k}
      (a : Invocation U) (y : Mixed.Ticket a.R e) (c : Controller),
      c.layers = layer → c.arm .early = early → c.arm .late = late →
      a.credit ≤ N → FrameTable.Pointwise y.frame →
      (a.site y).VisibleLayers m visibleFormat c N →
      Starts (a.site y) first last m (c.layers.fee N) N →
      (a.site y).VisibleComparisons m c N :=
  restoration m t W layer first last

#print axioms scripts
#print axioms arms
#print axioms GI.Quartic.OrdinaryRAM.Regular.Rows.Weight.total

end GI.Verification.QuarticOrdinaryRowDialogueAudit
