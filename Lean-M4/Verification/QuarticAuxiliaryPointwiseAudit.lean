import GITheory.FPT.Classification
import Isomorphism.First.Quartic.First.Linear.Jobs.Pointwise.Installed
import Isomorphism.First.Quartic.Ordinary.Provenance.Step

/-!
# Every ordinary ticket on the installed path has exact pointwise lifts

This check covers arbitrary table rates, including the zero-rate
specialization. The only logical input beyond the invocation itself
is the statement about simple factors used by the installed solver.
-/

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

namespace GI.Verification.QuarticAuxiliaryPointwiseAudit

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

open GI.RAM GI.Quartic.OrdinaryRAM GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Quartic.Model.Installed

theorem actual (base : Raised.Plan) (k : ℕ) (main : GI.CFSG.Factors) (op : ℕ)
    {d : ℕ} {hd : 5 ≤ d} (a : Invocation (install main (sources base k main op) d hd))
    {y : Mixed.Ticket a.R _} (hy : a.visited y) : FrameTable.Pointwise y.frame :=
  a.visited_pointwise (auxiliary_step base k main op a) hy

#print axioms GI.Abelian.Preliminary.Cover.Chart.Cut.frame_pointwise
#print axioms GI.Abelian.Types.Masking.masked
#print axioms GI.Faithful.Ordinary.Elementary.Task.principal_masked
#print axioms GI.Faithful.Ordinary.Elementary.Task.orbit_masked
#print axioms GI.Abelian.Types.Projection.Rows.Roster.masked
#print axioms GI.Abelian.Types.Projection.Rows.Roster.empty_clip
#print axioms GI.Abelian.Preliminary.GeneralPair.masked
#print axioms GI.Abelian.Preliminary.Paired.masked
#print axioms GI.Abelian.Preliminary.Cover.Chart.Valid.trivialPacked_clear
#print axioms Mixed.reentry_clear
#print axioms Linear.chart_clear
#print axioms Orbit.route_clear
#print axioms FullAttachment.action_clear
#print axioms Prepared.homogeneous_clear
#print axioms Prepared.inputs_clear
#print axioms Prepared.withTables_clear
#print axioms Invocation.auxiliary_of_clear
#print axioms sources_clear
#print axioms auxiliary_step
#print axioms actual

end GI.Verification.QuarticAuxiliaryPointwiseAudit
