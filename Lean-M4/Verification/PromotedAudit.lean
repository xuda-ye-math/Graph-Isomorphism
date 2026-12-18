import Isomorphism.First.Alternative.Kernel.Cells
import Isomorphism.First.Alternative.Promoted.Price

/-!
# Independent checks for the unrestricted exact strategy

The exact price comparison quantifies over every choice of answers
for the local expansion. Agreement of the reply packets uses
the separate correctness hypothesis. The prefix version also builds
the kernel on the machine from just the labels and original packet.
-/

noncomputable section
namespace GI.Verification.PromotedAudit

open GI.Faithful.Ordinary.Exact.Unrestricted
open GI.Graph.FirstPlans.Alternative.Promoted

#print axioms cut_correct
#print axioms whole_correct
#print axioms cut_priced
#print axioms whole_priced
#print axioms Family.first
#print axioms Family.second
#print axioms registered_unchanged
#print axioms rates
#print axioms Family.agreement
#print axioms Family.same_packet
#print axioms promote
#print axioms Partitioner.enter
#print axioms algorithm
#print axioms program_eq
#print axioms GI.RAM.FrameTable.Kernel.prefix_group
#print axioms GI.RAM.FrameTable.Kernel.computed_group
#print axioms GI.RAM.FrameTable.Kernel.prepare_run
#print axioms LabelCode.run_full
#print axioms producer
#print axioms GI.promotedCellProgram_bound
#print axioms GI.main_of_models_and_promotedCells
#print axioms GI.prefixCellProgram_bound
#print axioms GI.main_of_models_and_prefixCells

end GI.Verification.PromotedAudit
