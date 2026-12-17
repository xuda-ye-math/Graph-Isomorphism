import Isomorphism.Quartic.Affine.Digit.Provider
import GIReduce.Bound.Enumeration.Inflation.Scale
import Isomorphism.Enumeration.Affine.Digit.Advance
import Isomorphism.Enumeration.Affine.Digit.Execution
import Isomorphism.Enumeration.Affine.Digit.Interface
import Isomorphism.Enumeration.Affine.Short.Provider

/-!
# The digit routine for the fixed short-intersection engine
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Digit

theorem enumerationRuns (i : ℕ) (solve : Solvable.Solver) : EnumerationRuns i GI.Quartic.Inflation.engine :=
  Cursor.enumerationExecute (enumerationAdvances solve (Descent.enumerationIntersections i (1+i)))

end GI.RAM.First.Quartic.Inflation.Affine.Digit
