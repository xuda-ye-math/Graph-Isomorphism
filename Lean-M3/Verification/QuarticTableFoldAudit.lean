import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Fold
import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Meet

/-!
# Replaying a bounded sequence of adaptive intersections

The cursor stops before the first interrupted update. A uniform size
bound is needed only for completed accumulators.
-/

namespace GI.Verification.QuarticTableFoldAudit

#print axioms GI.Quartic.TableRAM.shrinkWord
#print axioms GI.Quartic.TableRAM.paddedWord
#print axioms GI.Quartic.TableRAM.pairWord
#print axioms GI.Quartic.TableRAM.strippedWord
#print axioms GI.Quartic.TableRAM.pairRead
#print axioms GI.Quartic.TableRAM.Base.send
#print axioms GI.Quartic.TableRAM.Base.meet
#print axioms GI.Quartic.OrdinaryRAM.Regular.Layers.Fold.bound
#print axioms GI.Quartic.OrdinaryRAM.Regular.Layers.Fold.advance
#print axioms GI.Quartic.OrdinaryRAM.Regular.Layers.Fold.read
#print axioms GI.Quartic.OrdinaryRAM.Regular.Layers.Fold.tick
#print axioms GI.Quartic.OrdinaryRAM.Regular.Layers.Fold.run
#print axioms GI.Quartic.OrdinaryRAM.Regular.Layers.Fold.finish
#print axioms GI.Quartic.OrdinaryRAM.Regular.Layers.Plays.fold

end GI.Verification.QuarticTableFoldAudit
