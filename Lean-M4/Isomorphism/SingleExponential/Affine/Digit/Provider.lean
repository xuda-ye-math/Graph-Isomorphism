import Isomorphism.Quartic.Affine.Digit.Provider
import GIReduce.Bound.SingleExponential.Inflation.Scale
import Isomorphism.SingleExponential.Affine.Digit.Advance
import Isomorphism.SingleExponential.Affine.Digit.Execution
import Isomorphism.SingleExponential.Affine.Digit.Interface
import Isomorphism.SingleExponential.Affine.Short.Provider

/-!
# The digit routine for the fixed short-intersection engine
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Digit

theorem singleExponentialRuns (i : ℕ) (solve : Solvable.Solver) : SingleExponentialRuns i GI.Quartic.Inflation.engine :=
  Cursor.singleExponentialExecute (singleExponentialAdvances solve (Descent.singleExponentialIntersections i (1+i)))

end GI.RAM.First.Quartic.Inflation.Affine.Digit
