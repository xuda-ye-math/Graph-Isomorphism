import Isomorphism.First.Quartic.Projection.Inflation.Linear.Job
import GIReduce.Bound.Enumeration.Inflation.Scale

/-!
# A uniform comparison on the original numbered pair domain
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation.Linear

open GI.Faithful GI.Faithful.Layer GI.FiniteAlgebra.Transport ShortRead

namespace Job

variable {i : ℕ} (x : Job i)

abbrev enumerationBudget := GI.Enumeration.Inflation.capacity x.d i x.N

end Job
end GI.RAM.QuarticProjection.Inflation.Linear
