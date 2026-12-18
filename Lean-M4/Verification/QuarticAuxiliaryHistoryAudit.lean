import Isomorphism.First.Quartic.First.Linear.Jobs.Reach.Dispatch

/-!
# Checking the two semantic guards at honest prefixes

The witnesses for the saved probe and attachment table are obtained
from actual preceding calls. Neither hypothesis is supplied by the
RAM program or assumed as an extra interface condition.
-/

namespace GI.Verification.QuarticAuxiliaryHistoryAudit

open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Enumeration
open GI.Quartic.Model.Installed GI.Quartic.OrdinaryRAM

#print axioms GI.Faithful.Ordinary.Elementary.Task.linear_seen
#print axioms Script.assemble_meets
#print axioms split_meets
#print axioms Prepared.homogeneous_meets
#print axioms Prepared.transport_meets
#print axioms Prepared.inputs_gated
#print axioms Prepared.withTables_gated
#print axioms Invocation.ordinary_meets
#print axioms Invocation.auxiliary_meets
#print axioms Invocation.reached_gate
#print axioms sources_gated
#print axioms eligible
#print axioms probe_valid
#print axioms attachment_gate
#print axioms principal_ready
#print axioms attachment_ready

end GI.Verification.QuarticAuxiliaryHistoryAudit
