import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Computes
import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Orbit

/-!
# The ordered orbit driver and the two physical table adapters

The orbit driver consumes one row executor, with its index and a bound
on the size of a completed accumulator. The adapter checks concern use
of a table family and do not certify its primitive row executor.
-/

namespace GI.Verification.QuarticTableOrbitAudit

#print axioms GI.Quartic.TableRAM.Computes.bound
#print axioms GI.Quartic.TableRAM.Computes.inner
#print axioms GI.Quartic.TableRAM.Computes.direct
#print axioms GI.Quartic.TableRAM.Computes.split
#print axioms GI.Quartic.TableRAM.Series.append
#print axioms GI.Quartic.TableRAM.Series.update
#print axioms GI.Quartic.TableRAM.Series.requests
#print axioms GI.Quartic.TableRAM.Series.included
#print axioms GI.Quartic.TableRAM.Series.visible
#print axioms GI.Quartic.TableRAM.Available.weaken
#print axioms GI.Quartic.TableRAM.ordered
#print axioms GI.Quartic.TableRAM.Ready.first
#print axioms GI.Quartic.TableRAM.Ready.next
#print axioms GI.Quartic.TableRAM.Executes.bind
#print axioms GI.Quartic.TableRAM.Base.start
#print axioms GI.Quartic.TableRAM.Session.compact
#print axioms GI.Quartic.TableRAM.advance
#print axioms GI.Quartic.TableRAM.combine

end GI.Verification.QuarticTableOrbitAudit
