import GITheory.FPT.Classification
import Isomorphism.Quartic.Model.Reduced.Execution
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Complete

/-!
# Graph isomorphism at bounded maximum degree is fixed-parameter tractable

The only input to this theorem is the classification of finite simple
groups. The program, its correctness and a computable bound with a
uniform polynomial exponent are provided by the proof.
-/

namespace GI

/-- A single deterministic program decides isomorphism of simple graphs
of maximum degree at most `d` in time `f d * (n + 2)^c`, with a positive
computable function `f` and an absolute constant `c`. -/
theorem fpt_of_cfsg (cfsg : GI.CFSG) : UniformFPTGI :=
  Quartic.Model.Reduced.Installed.fpt_of_execution cfsg.factors
    RAM.First.Quartic.Inflation.Affine.Terminal.fixed_visible

end GI
