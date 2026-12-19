import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Program

/-!
# Installed principal replay

The marked reply, every packet and both projections of the event log
come from the same installed series. The table machine is the only
further uniform routine supplied when choosing the principal program.
-/

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

namespace GI.Verify.QuarticPrincipalProgram

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

open GI.Quartic GI.Quartic.OrdinaryRAM.Regular
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
open GI.Faithful.Ordinary.Frame

example (t₀ : Raised.Plan) {ρ : Tables.Rates}
    (T : ∀ d, 5 ≤ d → Tables.Reduction ρ d) (good : TableRAM.EnumerationComputes T)
    (layer : Routine) (m : ℕ) : Provides t₀ T layer m PrincipalAt :=
  principal_program (timing := OrdinaryRAM.Timing.direct) t₀ T good layer m

#print axioms Seen.playStamped
#print axioms Origin.observations
#print axioms Origin.queries
#print axioms Origin.delivery
#print axioms Principal.Installed.channels
#print axioms Origin.compact_chart
#print axioms Origin.paid
#print axioms Session.complete
#print axioms principal_program

end GI.Verify.QuarticPrincipalProgram
