import Isomorphism.First.Enumeration.Table.Dispatch
import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Installed

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

namespace GI.Verification.QuarticAttachmentRAMAudit

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

open GI.Quartic.Model.Reduced.Installed
open GI.Quartic.Large.Linear.Jobs.AttachRAM

theorem attachment (main : GI.CFSG.Factors)
    (run : Quartic.TableRAM.EnumerationResidualRuns
      (fun _ hd => Tables.Fixed.Prefix.service base.rates hd main.aut)) :
    ScriptFor main .attachment :=
  attachment_of_tables main (Quartic.TableRAM.enumerationMatching base.rates (fun _ _ => main.aut) run)

#print axioms Comparison.plays
#print axioms Given.execute
#print axioms Scene.trace
#print axioms attachment

end GI.Verification.QuarticAttachmentRAMAudit
