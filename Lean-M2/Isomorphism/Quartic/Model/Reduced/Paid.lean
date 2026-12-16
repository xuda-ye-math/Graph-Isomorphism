import GITheory.FPT.Classification
import Isomorphism.Quartic.Model.Reduced.Visible
import Isomorphism.Quartic.Model.Reduced.Policy
import Isomorphism.First.Quartic.First.Linear.Engine.Replay
import Isomorphism.First.Quartic.Ordinary.RowSource.Entry
import Isomorphism.First.Quartic.Ordinary.Residual.Funded

/-!
# A graph machine with visible ordinary visits

The entry conversion reconstructs the numbered top action using the
visible owner map. Later invocations transmit that action explicitly.
The same deterministic solvable computation drives the linear prefix,
the upper arm and the final projection. All three share a fixed program
before the input graphs and the maximum degree are chosen.
-/

noncomputable section

namespace GI.Quartic.Model.Reduced.Paid

open GI.Bound GI.Faithful.Ordinary GI.RAM.First.Quartic.Inflation
open GI.Quartic.Exact.Funding (Actions Capped)
open GI.Quartic.OrdinaryRAM (Sources Components)
open GI.Quartic.OrdinaryRAM.Components (tariff Implements concrete)

variable (base : Frame.Raised.Plan) (k : ℕ) (find w b : Monomial)
    (r : Tables.Rates) (main : GI.CFSG.Factors)
    (c : ℕ → Monomial) (get : Sources (tariff base k find w r c) k)
    (capped : Capped b c) (solve : Solvable.Solver)

abbrev handlers : Actions base k find w r c :=
  OrdinaryRAM.actions get

variable (B : Components)
    (ok : Implements base k find w r c main get B (Large.Linear.Engine.traversal solve)
      Table.reserve)

/-- One physical chronological replay for the two possible frame entries. -/
def replay : Large.Entry.Replay Table.reserve
    (Budgeted.Paid.solvers base k find w b r main c (handlers base k find w r c get)) :=
  let W := Large.Linear.Engine.traversal solve
  let K := concrete base k B W Table.reserve
  Large.Linear.Engine.replay solve (operation (Exact.Funding.fixed base k find w b r) k)
    (K.visibleResidual base k find w b r main c (handlers base k find w r c get)
      Table.reserve (OrdinaryRAM.Regular.Layers.prepare Table.reserve)
      (Components.funded base k find w r c main get B W Table.reserve ok))

variable {a : ℕ}
    (L : ∀ d, GI.Vector.Affine.LinearSolver d (Budgeted.Paid.rules base k find w b r).index)
    (s : Affine.Nonprincipal.Semantic (Budgeted.Paid.rules base k find w b r).index)
    (hL : ∀ d, (L d).Priced a)
    (hp : Affine.Descent.LinearRoutine L) (hs : s.backend.routine)

def machine : RAM.Program :=
  Policy.program (Budgeted.Paid.rules base k find w b r) L s hL solve hp hs
    (Budgeted.Paid.solvers base k find w b r main c (handlers base k find w r c get))
    (replay base k find w b r main c get solve B ok)

include capped in
theorem window :
    HasWindow (machine base k find w b r main c get solve B ok L s hL hp hs) :=
  Policy.window (Budgeted.Paid.rules base k find w b r) L s hL solve hp hs
    (Budgeted.Paid.solvers base k find w b r main c (handlers base k find w r c get))
    (replay base k find w b r main c get solve B ok)
    (Budgeted.Paid.correct base k find w b r main c (handlers base k find w r c get))
    (Budgeted.Paid.priced base k find w b r main c (handlers base k find w r c get) capped)

include capped hL hp hs ok in
theorem uniform : UniformQuarticGI ∧ QuarticPolynomialWindow :=
  let h := window base k find w b r main c get capped solve B ok L s hL hp hs
  ⟨h.uniform,h.polynomial⟩

end GI.Quartic.Model.Reduced.Paid
