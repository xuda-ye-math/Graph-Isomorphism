import Isomorphism.First.Quartic.Projection.Inflation.Listed.Program
import GIReduce.Bound.Enumeration.Inflation.Scale
import Isomorphism.First.Enumeration.Projection.Inflation.Listed.Assemble
import Isomorphism.First.Enumeration.Projection.Inflation.Walk.Interface

/-!
# Listed steps in the ordinary inflation walk
-/

namespace GI.RAM.QuarticProjection.Inflation.Marked

open Formula

theorem enumerationProgram (k i : ℕ) : Nonempty (EnumerationListedProgram k i) :=
  Request.enumerationCompile k i word

end GI.RAM.QuarticProjection.Inflation.Marked
