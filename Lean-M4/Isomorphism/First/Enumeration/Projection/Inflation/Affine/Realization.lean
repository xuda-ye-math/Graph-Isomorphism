import Isomorphism.First.Quartic.Projection.Inflation.Affine.Realization
import GIReduce.Bound.Enumeration.Inflation.Projection
import GIReduce.Bound.Enumeration.Inflation.Scale
import Isomorphism.Enumeration.Affine.Advance.Result
import Isomorphism.Enumeration.Affine.Digit.Provider
import Isomorphism.Enumeration.Affine.Induced.Result
import Isomorphism.Enumeration.Affine.Nonprincipal.Backend
import Isomorphism.Enumeration.Affine.Principal.Ending
import Isomorphism.Enumeration.Affine.Principal.Result
import Isomorphism.Enumeration.Affine.Seed.Result
import Isomorphism.Enumeration.Affine.Short.Provider
import Isomorphism.First.Enumeration.Projection.Inflation.Affine.Policy

/-!
# Execution of the ordered affine algorithms
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation.Affine

open GI.Vector.Affine GI.RAM.First.Quartic.Inflation
open GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent
open GI.Quartic.Inflation (engine)

variable (main : GI.CFSG.Factors) (i : ℕ)

theorem nonlinear_realized_enumeration : (nonlinear main i).backend.enumerationRoutine :=
  Seed.enumerationConcrete main (automorphism main) i

theorem ending_realized_enumeration (solve : Solvable.Solver) : (ending i).EnumerationRuns :=
  Induced.ending_runs_enumeration Letters.images Letters.visible engine
    (Descent.enumerationIntersections i (Price.domainPower autPower i)) (Digit.enumerationRuns i solve)

theorem linear_realized_enumeration (solve : Solvable.Solver) : EnumerationLinearRoutine (linear main i) :=
  Principal.Ending.enumerationRuns (automorphism main) (ending i)
    (Principal.enumerationAdvances i (automorphism main)) Principal.assembles (ending_realized_enumeration i solve)

end GI.RAM.QuarticProjection.Inflation.Affine
