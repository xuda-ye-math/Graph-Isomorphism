import Isomorphism.First.Quartic.Projection.Inflation.Walk.Leaves
import Isomorphism.First.Quartic.Projection.Inflation.Affine.Complete

/-!
# The ordinary residual for a chosen pair of affine backends

The projection follows the actual list order produced by the selected
linear and nonlinear algorithms. The main loop is independent of the
internal representation of the two algorithms.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation

open GI.Vector.Affine (LinearSolver)
open GI.RAM.First.Quartic.Inflation.Affine.Descent
open GI.Quartic.Inflation (projection)

variable {k i e b : ℕ} (L : ∀ d, LinearSolver d i)
    (s : GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal.Semantic i)
    (hL : ∀ d, (L d).Priced b)

def ordinaryPolicy (e d : ℕ) :=
  projection (policy L s d).solver (policy_priced L s hL d) e

def fromPolicy (solve : GI.RAM.First.Quartic.Inflation.Solvable.Solver)
    (V : Linear.VectorLeaf (k+4) i (fun d => (policy L s d).solver) (policy_priced L s hL)) :
    OrdinaryResidual k (fun d _ => ordinaryPolicy L s hL e d) :=
  program (Marked.program (k+2) i).some (Linear.basic (Linear.solvable (k+4) i solve))
    (Linear.vector V) (Chief.program (k+2) i e)

def fromRoutines (solve : GI.RAM.First.Quartic.Inflation.Solvable.Solver)
    (hp : LinearRoutine L) (hs : s.backend.routine) :
    OrdinaryResidual k (fun d _ => ordinaryPolicy L s hL e d) :=
  fromPolicy L s hL solve (Affine.complete L s hL hp hs)

end GI.RAM.QuarticProjection.Inflation
