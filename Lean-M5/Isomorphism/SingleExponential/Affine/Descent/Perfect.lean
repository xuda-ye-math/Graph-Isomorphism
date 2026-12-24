import Isomorphism.First.Quartic.Projection.Inflation.Affine.Dispatch
import GIReduce.Bound.SingleExponential.Inflation.Projection
import GIReduce.Bound.SingleExponential.Inflation.Scale
import Isomorphism.SingleExponential.Affine.Descent.Routine
import Isomorphism.SingleExponential.Affine.Nonprincipal.Backend
import Isomorphism.SingleExponential.Affine.Nonprincipal.Result
import Isomorphism.SingleExponential.Affine.Descent.LeafFlow
import Isomorphism.SingleExponential.Affine.Descent.Policy

/-!
# Compiling the semantic perfect-section replacement
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open GI.Vector.Affine

variable {i : ℕ} (L : ∀ d, LinearSolver d i) (s : Nonprincipal.Semantic i)

theorem policy_other_singleExponential (hn : SingleExponentialNonlinearRoutine s) : SingleExponentialOtherBranch (policy L s) := by
  intro α e k
  exact (hn e k).congr (fun _ => rfl) (fun a => (policy_nonlinear L s (e a)).symm)

theorem policy_simple_singleExponential (hp : SingleExponentialLinearRoutine L) (hs : s.backend.singleExponentialRoutine) :
    SingleExponentialSimple (policy L s) :=
  simple_via_singleExponential _ _ (policy_linear L s) hp
    (policy_other_singleExponential L s (Nonprincipal.Semantic.singleExponentialSolve hs))

end GI.RAM.First.Quartic.Inflation.Affine.Descent
