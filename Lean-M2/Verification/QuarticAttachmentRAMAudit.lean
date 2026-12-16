import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Installed

namespace GI.Verification.QuarticAttachmentRAMAudit

open GI.Quartic.Model.Reduced.Installed
open GI.Quartic.Large.Linear.Jobs.AttachRAM

theorem attachment (main : GI.CFSG.Factors)
    (run : Quartic.TableRAM.ResidualRuns
      (fun _ hd => Tables.Fixed.Prefix.service base.rates hd main.aut)) :
    ScriptFor main .attachment :=
  attachment_of_tables main (Quartic.TableRAM.matching base.rates (fun _ _ => main.aut) run)

#print axioms Comparison.plays
#print axioms Given.execute
#print axioms Scene.trace
#print axioms attachment

end GI.Verification.QuarticAttachmentRAMAudit
