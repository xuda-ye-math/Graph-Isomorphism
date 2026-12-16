import Isomorphism.First.Alternative.Ordinary.Registered

/-!
# Checks of the independently priced ordinary passes

The earlier prefix selector is instantiated with the proved terminal
labels. The lower-level interface verifies a fixed prepared packet and
a substituted source program, including the costs of all saved words.
-/

namespace GI.Verification.OrdinarySourceAudit

open GI.Graph.FirstPlans.Alternative.Promoted

#print axioms GI.prefixPrimitiveProgram_bound
#print axioms GI.prefixAdjustedProgram_bound
#print axioms canonicalLabels
#print axioms GI.canonicalProgram_bound
#print axioms GI.main_of_models_and_canonical
#print axioms GI.Graph.FirstPlans.Alternative.Candidate.Source.Eval.substitute
#print axioms Family.first_size
#print axioms Family.first_cost
#print axioms Family.second_cost
#print axioms GI.RAM.FrameTable.Single.word_length
#print axioms GI.RAM.FrameTable.Single.prepare_run
#print axioms whole_entry
#print axioms SecondBlock.expanded
#print axioms substitution_price
#print axioms combine
#print axioms GI.ordinaryProgram_bound
#print axioms GI.main_of_models_and_ordinaryBlocks

end GI.Verification.OrdinarySourceAudit
