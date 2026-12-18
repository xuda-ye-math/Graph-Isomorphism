import GITheory.FPT.Classification
import Isomorphism.First.Quartic.Projection.Inflation.Walk.Classified
import Isomorphism.First.Quartic.Projection.Inflation.Linear.Program
import Isomorphism.First.Quartic.Projection.Inflation.Linear.Solvable
import Isomorphism.First.Quartic.Projection.Inflation.Chief.Program

/-!
# The ordinary residual in terms of singleton operations

The two elementary routines receive two more scratch registers for
their own comparison traversal. The listed computation and all entry
and exit transformations are fixed.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation

open GI.Quartic.Inflation (affine affine_priced classified)

def fromLeaves (main : GI.CFSG.Factors) {k i e : ℕ}
    (P : Linear.SolvableLeaf (k+4) i)
    (V : Linear.VectorLeaf (k+4) i (fun d => affine main d i) (fun d => affine_priced main d i)) :
    OrdinaryResidual k (fun d _ => classified main d i e) :=
  classifiedProgram main (Linear.basic P) (Linear.vector V) (Chief.program (k+2) i e)

def fromTransport (main : GI.CFSG.Factors) {k i e : ℕ}
    (solve : GI.RAM.First.Quartic.Inflation.Solvable.Solver)
    (V : Linear.VectorLeaf (k+4) i (fun d => affine main d i) (fun d => affine_priced main d i)) :
    OrdinaryResidual k (fun d _ => classified main d i e) :=
  fromLeaves main (Linear.solvable (k+4) i solve) V

end GI.RAM.QuarticProjection.Inflation
