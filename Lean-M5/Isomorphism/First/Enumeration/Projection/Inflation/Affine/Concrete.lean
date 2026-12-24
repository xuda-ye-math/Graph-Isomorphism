import Isomorphism.First.Quartic.Projection.Inflation.Affine.Concrete
import GIReduce.Bound.Enumeration.Inflation.Projection
import GIReduce.Bound.Enumeration.Inflation.Scale
import Isomorphism.First.Enumeration.Projection.Inflation.Affine.Complete
import Isomorphism.First.Enumeration.Projection.Inflation.Affine.Policy
import Isomorphism.First.Enumeration.Projection.Inflation.Affine.Realization
import Isomorphism.First.Enumeration.Projection.Inflation.Linear.Leaf

/-!
# The concrete affine vector leaf
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation.Affine

open GI.Faithful GI.Faithful.Layer GI.Vector.Affine GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable (main : GI.CFSG.Factors) (i : ℕ)

theorem principal_realized_enumeration : EnumerationLinearRoutine (linear main i) :=
  linear_realized_enumeration main i Solvable.solver

def enumerationConcrete (k : ℕ) :
    Linear.EnumerationVectorLeaf k i
      (fun d => (policy (linear main i) (nonlinear main i) d).solver) (priced main i) :=
  enumerationComplete _ _ (linear_priced main i) (principal_realized_enumeration main i) (nonlinear_realized_enumeration main i)

end GI.RAM.QuarticProjection.Inflation.Affine
