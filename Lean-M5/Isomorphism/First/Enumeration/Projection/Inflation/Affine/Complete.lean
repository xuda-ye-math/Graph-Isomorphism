import Isomorphism.First.Quartic.Projection.Inflation.Affine.Complete
import GIReduce.Bound.Enumeration.Inflation.Projection
import GIReduce.Bound.Enumeration.Inflation.Scale
import Isomorphism.Enumeration.Affine.Nonprincipal.Backend
import Isomorphism.First.Enumeration.Projection.Inflation.Affine.Assemble
import Isomorphism.First.Enumeration.Projection.Inflation.Affine.Policy
import Isomorphism.First.Enumeration.Projection.Inflation.Linear.Leaf

/-!
# The affine service with all algebraic decisions internal
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation.Affine

open GI.Vector.Affine GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent
open GI.RAM.Quartic Formula

variable {i k b : ℕ} (L : ∀ d, LinearSolver d i) (s : Nonprincipal.Semantic i)
    (hL : ∀ d, (L d).Priced b) (hp : EnumerationLinearRoutine L) (hs : s.backend.enumerationRoutine)

def enumerationComplete (hL : ∀ d, (L d).Priced b) (hp : EnumerationLinearRoutine L) (hs : s.backend.enumerationRoutine) :
    Linear.EnumerationVectorLeaf k i (fun d => (policy L s d).solver) (policy_priced L s hL) :=
  enumerationAssembled L s hL hp hs Nonunit.twisted

end GI.RAM.QuarticProjection.Inflation.Affine
