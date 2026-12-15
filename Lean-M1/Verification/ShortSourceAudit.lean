import Isomorphism.First.Alternative.Short.Source.Registered

/-!
# The cut in the original short-request representation

The adapter builds both actions from the original two packets, then
executes one internal call. Structural work, rather than any lower
bound on the operation exponent, controls the emitted packet length.
-/

namespace GI.Verification.ShortSourceAudit

open GI.Graph.FirstPlans.Alternative.Promoted
open GI.RAM.ShortRead

#print axioms block_table
#print axioms row_table
#print axioms Shape.pair
#print axioms Shape.coset
#print axioms ambient
#print axioms relations
#print axioms raw_word
#print axioms GI.RAM.ShortRead.program
#print axioms GI.Faithful.Short.extract_wire
#print axioms Family.cut_charge
#print axioms Family.cut_price
#print axioms GI.Graph.FirstPlans.Alternative.Candidate.Source.Eval.slot
#print axioms ShortCompiler.step
#print axioms CutBlock.request_price
#print axioms CutBlock.first
#print axioms GI.shortCutProgram_bound
#print axioms GI.main_of_models_and_shortCut

end GI.Verification.ShortSourceAudit
