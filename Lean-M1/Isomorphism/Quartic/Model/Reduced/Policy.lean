import Isomorphism.Quartic.Model.Reduced.Alternate
import Isomorphism.Quartic.Model.Table
import Isomorphism.First.Quartic.Projection.Inflation.Walk.Policy

/-!
# A graph projection with replaceable linear and perfect-section algorithms

The proof uses the semantic output and the cost of the chosen
procedures. In particular a different order on output generators is
carried through the inflated comparison, cyclic tests and graph calls.
-/

noncomputable section

namespace GI.Quartic.Model.Reduced.Policy

open GI.Faithful GI.Faithful.Ordinary GI.RAM.First.Quartic.Inflation
open GI.RAM.First.Quartic.Inflation.Affine.Descent (policy_priced requestPower LinearRoutine)
open GI.RAM.QuarticProjection.Inflation (ordinaryPolicy fromRoutines)

variable {b : ℕ} (p : Rules) (L : ∀ d, GI.Vector.Affine.LinearSolver d p.index)
    (s : Affine.Nonprincipal.Semantic p.index) (hL : ∀ d, (L d).Priced b)

def chosen (d : ℕ) (_ : 5 ≤ d) : OrdinaryProjection d p.index :=
  ordinaryPolicy L s hL 0 d

theorem correct (d : ℕ) (hd : 5 ≤ d) : (chosen p L s hL d hd).Correct :=
  GI.Quartic.Inflation.projection_correct _ (policy_priced L s hL d) 0

theorem priced (d : ℕ) (hd : 5 ≤ d) :
    OrdinaryPriced (chosen p L s hL d hd) (GI.Quartic.Inflation.price p.index (requestPower b) 0) :=
  GI.Quartic.Inflation.projection_priced _ (policy_priced L s hL d) 0 hd

variable (solve : Solvable.Solver) (hp : LinearRoutine L) (hs : s.backend.routine)
    (S : Large.Solvers p) (Q : Large.Entry.Replay Table.reserve S)

def program : RAM.Program :=
  let U := fromRoutines (k := Table.reserve+1) (e := 0) L s hL solve hp hs
  let W := Alternate.layers (p := p) 0 (chosen p L s hL) (correct p L s hL) U
  layerProgram Table.reserve Table.unitRates
    (Table.prepared 40 Table.reserve Table.unitRates le_rfl).code Q.code W.code

theorem window (hc : ∀ d hd, (S d hd).Correct) (hb : ∀ d hd, Exact.Priced (S d hd)) :
    HasWindow (program p L s hL solve hp hs S Q) :=
  Alternate.window S 0 hc hb (reserve_min Table.unitRates)
    (Table.prepared 40 Table.reserve Table.unitRates le_rfl)
    (chosen p L s hL) (correct p L s hL) (priced p L s hL) Q
    (fromRoutines (k := Table.reserve+1) (e := 0) L s hL solve hp hs)

end GI.Quartic.Model.Reduced.Policy
