import GITheory.FPT.Classification
import Isomorphism.First.Quartic.Projection.Inflation.Walk.Program
import Isomorphism.First.Quartic.Projection.Inflation.Listed.Program
import GIReduce.Bound.Quartic.Inflation.Classified

/-!
# Specialization to the classified affine procedure

The listed comparison and the complete reverse traversal are built
here. The other local implementations use the same two reserved
registers, so their workspaces may overlap.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation

open GI.Quartic.Inflation (affine affine_priced classified)

def classifiedProgram (main : GI.CFSG.Factors) {k i e : ℕ}
    (P : BasicLinearProgram (k+2) i)
    (V : VectorProgram (k+2) i (fun d => affine main d i) (fun d => affine_priced main d i))
    (C : ChiefProgram (k+2) i e) :
    OrdinaryResidual k (fun d _ => classified main d i e) :=
  program (Marked.program (k+2) i).some P V C

end GI.RAM.QuarticProjection.Inflation
