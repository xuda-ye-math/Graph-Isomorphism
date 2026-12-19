import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Split.Packet

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

namespace GI.Verification.QuarticSplitRAMAudit

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

open GI.Quartic.Large.Linear.Jobs.VectorRAM
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Split

theorem physical : Division := division

#print axioms splits
#print axioms Input.probe
#print axioms Input.table
#print axioms physical

end GI.Verification.QuarticSplitRAMAudit
