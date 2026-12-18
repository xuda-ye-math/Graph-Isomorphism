import GITheory.FPT.Classification
import Isomorphism.First.Quartic.Projection.Inflation.Affine.Concrete

/-!
# A uniform affine vector leaf from classification

The choice of classification is visible, and the two ordered routines
are produced internally. No routine or running-time assumption occurs
in the statement.
-/

namespace GI.Verification.QuarticAffineConcreteAudit

open GI.RAM.First.Quartic.Inflation.Affine.Descent
open GI.RAM.QuarticProjection.Inflation GI.RAM.QuarticProjection.Inflation.Affine

theorem routines (main : GI.CFSG.Factors) (i : ℕ) :
    LinearRoutine (linear main i) ∧ (nonlinear main i).backend.routine :=
  ⟨principal_realized main i, nonlinear_realized main i⟩

noncomputable def leaf (main : GI.CFSG.Factors) (i k : ℕ) :
    Linear.VectorLeaf k i
      (fun d => (policy (linear main i) (nonlinear main i) d).solver) (priced main i) :=
  concrete main i k

#print axioms GI.RAM.First.Quartic.Inflation.Solvable.solver
#print axioms routines
#print axioms simple_realized
#print axioms leaf
#print axioms concrete_quartic

end GI.Verification.QuarticAffineConcreteAudit
