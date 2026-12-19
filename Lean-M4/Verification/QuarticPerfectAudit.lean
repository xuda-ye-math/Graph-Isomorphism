import Isomorphism.First.Enumeration.Table.Dispatch
import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import Isomorphism.Quartic.Model.Reduced.Active

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

namespace GI.Verification.QuarticPerfectAudit

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

open GI.Quartic.Model.Reduced.Installed
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl

theorem active (main : GI.CFSG.Factors)
    (run : Quartic.TableRAM.EnumerationResidualRuns
      (fun _ hd => Tables.Fixed.Prefix.service base.rates hd main.aut))
    (top : ActiveArm main ExternalAt) (linear : ActiveArm main PrincipalAt) :
    ActiveRoutineExists main := by
  exact active_of_tables main
    (Quartic.TableRAM.enumerationMatching base.rates (fun _ _ => main.aut) run) top linear

#print axioms Perfect.orbit_program
#print axioms active

end GI.Verification.QuarticPerfectAudit
