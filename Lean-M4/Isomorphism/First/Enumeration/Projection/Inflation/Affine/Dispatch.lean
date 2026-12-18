import Isomorphism.First.Quartic.Projection.Inflation.Affine.Dispatch
import GIReduce.Bound.Enumeration.Inflation.Projection
import GIReduce.Bound.Enumeration.Inflation.Scale
import Isomorphism.Enumeration.Affine.Descent.Routine
import Isomorphism.Enumeration.Affine.Nonprincipal.Backend
import Isomorphism.Enumeration.Affine.Nonprincipal.Result
import Isomorphism.First.Enumeration.Projection.Inflation.Affine.LeafFlow
import Isomorphism.First.Enumeration.Projection.Inflation.Affine.Policy

/-!
# Compiling the semantic perfect-section replacement
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open GI.Vector.Affine

variable {i : ℕ} (L : ∀ d, LinearSolver d i) (s : Nonprincipal.Semantic i)

theorem policy_other_enumeration (hn : EnumerationNonlinearRoutine s) : EnumerationOtherBranch (policy L s) := by
  intro α e k
  exact (hn e k).congr (fun _ => rfl) (fun a => (policy_nonlinear L s (e a)).symm)

theorem policy_simple_enumeration (hp : EnumerationLinearRoutine L) (hs : s.backend.enumerationRoutine) :
    EnumerationSimple (policy L s) :=
  simple_via_enumeration _ _ (policy_linear L s) hp
    (policy_other_enumeration L s (Nonprincipal.Semantic.enumerationSolve hs))

end GI.RAM.First.Quartic.Inflation.Affine.Descent
