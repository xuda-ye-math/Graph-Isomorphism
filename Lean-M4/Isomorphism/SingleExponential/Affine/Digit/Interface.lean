import Isomorphism.Quartic.Affine.Digit.Interface
import GIMachine.SingleExponential.Affine.Descent.Problem
import GIReduce.Bound.SingleExponential.Inflation.Scale

/-!
# Input and output of the residual digit solver
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Digit

open GI.Faithful GI.RAM.Quartic

def SingleExponentialRuns (i : ℕ) (E : GI.Vector.Affine.Short.Engine) :=
  Descent.Routine (fun z : Case i => z.d) (fun z => z.singleExponentialCap)
    Case.argument (fun z => z.output E)

end GI.RAM.First.Quartic.Inflation.Affine.Digit
