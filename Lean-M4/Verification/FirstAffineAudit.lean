import Isomorphism.First.Caller.Affine.Block

/-!
# Affine preparation and the physical clock of the prefix traversal

The radical engine, the short-interval splitter and the reindexed
register program are checked together. The two independent visible
inputs to the radical engine remain explicit in the final statement.
-/

namespace GI.Verification.FirstAffineAudit

open GI.RAM.First.Affine GI.Tables
open GI.Graph.FirstPlans.Frame.Layers.Primitive.Affine

#print axioms result_located
#print axioms RadicalRun.computer
#print axioms Refine.ordered
#print axioms Refine.chain_bound
#print axioms Refine.series_size
#print axioms prepared_word
#print axioms Request.build
#print axioms Front.build
#print axioms Launch.run
#print axioms start_eq
#print axioms input_eq
#print axioms fits
#print axioms prepare_run
#print axioms answers_good
#print axioms transfer
#print axioms price_eq
#print axioms width_le
#print axioms assembly_bound
#print axioms assemble
#print axioms block

end GI.Verification.FirstAffineAudit

