import Isomorphism.First.Quartic.Projection.Inflation.Affine.Realization

/-!
# Execution of the terminal principal computation

The induced step runs on the original saved instance. The concrete
comparison and the terminal step use the same short-domain engine.
-/

namespace GI.Verification.QuarticAffineInducedAudit

open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.QuarticProjection.Inflation.Affine

theorem induced_program (i : ℕ) (solve : Solvable.Solver) : (ending i).Runs :=
  ending_realized i solve

#print axioms Principal.advances
#print axioms Principal.assembles
#print axioms Letters.visible
#print axioms Induced.save_query
#print axioms Induced.ending_runs
#print axioms induced_program
#print axioms linear_realized
#print axioms nonlinear_realized

end GI.Verification.QuarticAffineInducedAudit
