import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Direct
import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Split
import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Packet

/-!
# The two numberings used by short table messages

The audit covers splitting and recombining wreath rows, retaining the
exact ordered script under substitution and implementing the direct
port. The split port also uses the separate local lifting calculation.
-/

namespace GI.Verification.QuarticTablePortsAudit

open GI.Quartic.TableRAM

#print axioms GI.Quartic.TableRAM.rows
#print axioms GI.Quartic.TableRAM.halves
#print axioms GI.Quartic.TableRAM.components
#print axioms GI.Quartic.TableRAM.merge
#print axioms GI.Quartic.TableRAM.projectList
#print axioms GI.Quartic.TableRAM.mergeList
#print axioms GI.Quartic.TableRAM.returnWord
#print axioms GI.Quartic.TableRAM.writeRows
#print axioms GI.Quartic.TableRAM.separate
#print axioms GI.Quartic.TableRAM.separateCoset
#print axioms GI.Quartic.TableRAM.pairRows
#print axioms GI.Quartic.TableRAM.encode
#print axioms GI.Quartic.TableRAM.requestWord
#print axioms GI.Quartic.TableRAM.Handles.restrict
#print axioms GI.Quartic.TableRAM.Handles.pull
#print axioms GI.Quartic.TableRAM.Handles.reindex
#print axioms GI.Quartic.TableRAM.Handles.ask
#print axioms GI.Quartic.TableRAM.Mode.correct
#print axioms GI.Quartic.TableRAM.Call.log_eq
#print axioms GI.Quartic.TableRAM.Call.answer_eq
#print axioms GI.Quartic.TableRAM.Call.size
#print axioms GI.Quartic.TableRAM.Call.sent
#print axioms GI.Quartic.TableRAM.Call.good
#print axioms GI.Quartic.TableRAM.adapted
#print axioms GI.Quartic.TableRAM.Call.step
#print axioms GI.Quartic.TableRAM.Call.singleton
#print axioms GI.Quartic.TableRAM.Call.translate
#print axioms GI.Quartic.TableRAM.Call.accepted
#print axioms GI.Quartic.TableRAM.direct
#print axioms GI.Quartic.TableRAM.Call.split_step
#print axioms GI.Quartic.TableRAM.Call.split_singleton
#print axioms GI.Quartic.TableRAM.Call.split_translate
#print axioms GI.Quartic.TableRAM.Call.split_accepted

end GI.Verification.QuarticTablePortsAudit
