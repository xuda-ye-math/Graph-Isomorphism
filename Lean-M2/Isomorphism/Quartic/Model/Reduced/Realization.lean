import GITheory.FPT.Classification
import Isomorphism.Quartic.Model.Reduced.Installed
import Isomorphism.First.Quartic.Projection.Inflation.Affine.Concrete
import GIModel.FPTOfQuartic

/-!
# Reduction to the visible ordinary controller

The solvable procedure and both affine leaves are fixed in the code.
Only the correctness and time of the physical ordinary components are
still required in this reduction. They are quantified at the installed
rates and at the graph program's actual register budget.
-/

noncomputable section

namespace GI.Quartic.Model.Reduced.Installed

open GI.RAM.First.Quartic.Inflation.Solvable (solver)
open GI.RAM.QuarticProjection.Inflation.Affine
  (linear nonlinear linear_priced principal_realized nonlinear_realized)

variable (main : GI.CFSG.Factors)
    (B : OrdinaryRAM.Components) (ok : Ready main solver B)

def realized : RAM.Program :=
  program main solver (linear main index) (nonlinear main index) (linear_priced main index)
    (principal_realized main index) (nonlinear_realized main index) B ok

theorem realized_window : HasWindow (realized main B ok) :=
  window main solver (linear main index) (nonlinear main index) (linear_priced main index)
    (principal_realized main index) (nonlinear_realized main index) B ok

include ok in
theorem fpt_of_components : UniformFPTGI :=
  (realized_window main B ok).uniform.fpt

end GI.Quartic.Model.Reduced.Installed
