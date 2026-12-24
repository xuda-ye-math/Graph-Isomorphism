import Isomorphism.Quartic.Affine.Short.Provider
import GIReduce.Bound.Enumeration.Inflation.Scale
import Isomorphism.Enumeration.Affine.Short.Interface
import Isomorphism.Enumeration.Affine.Short.Routine

/-!
# The short-intersection service for the classified projection
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open GI.Faithful GI.Vector.Affine
open GI.Quartic.Inflation (engine)

theorem enumerationIntersections (i b : ℕ) : EnumerationIntersections i b engine :=
  ShortDomain.enumerationConcrete i b

end GI.RAM.First.Quartic.Inflation.Affine.Descent
