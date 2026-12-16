import GITheory.FPT.Classification
import Isomorphism.Quartic.Model.Budgeted.Installed
import Isomorphism.Quartic.Model.Reduced.Paid

/-!
# Installed graph execution with the visible ordinary wire

The seed is fixed. It contributes no procedure or variable exponent.
The visible ordinary entry reconstructs the top action before starting
the loop, and every subsequent frame carries its own top action.
The remaining routine obligations concern this particular wire and
this particular family of semantic replies.
-/

noncomputable section

namespace GI.Quartic.Model.Reduced.Installed

open GI.Bound GI.Faithful.Ordinary GI.RAM.First.Quartic.Inflation
open GI.Vector.Homogeneous
open GI.Quartic.Model.Installed (work bound rates calls sources)
open GI.Quartic.OrdinaryRAM (Components)

def base : Frame.Raised.Plan :=
  let u : Monomial := ⟨0,0⟩
  ⟨0,Table.unitRates,0,u,u,0,⟨⟨u,u,u⟩,u,u,0⟩⟩

abbrev scope := Budgeted.Paid.rules base 0 Relative.corePrice
  (work 0) (bound 0) (rates 0)

abbrev index := scope.index

variable (main : GI.CFSG.Factors) (solve : Solvable.Solver)

abbrev Ready (B : Components) :=
  Components.Implements base 0 Relative.corePrice (work 0) (rates 0)
    (calls 0) main (sources base 0 main 0) B (Large.Linear.Engine.traversal solve)
    Table.reserve

variable {a : ℕ} (L : ∀ d, GI.Vector.Affine.LinearSolver d index)
    (s : Affine.Nonprincipal.Semantic index) (hL : ∀ d, (L d).Priced a)
    (hp : Affine.Descent.LinearRoutine L) (hs : s.backend.routine)
    (B : Components) (ok : Ready main solve B)

def program : RAM.Program :=
  Paid.machine base 0 Relative.corePrice (work 0) (bound 0) (rates 0)
    main (calls 0) (sources base 0 main 0) solve B ok L s hL hp hs

theorem window : HasWindow (program main solve L s hL hp hs B ok) :=
  Paid.window base 0 Relative.corePrice (work 0) (bound 0) (rates 0)
    main (calls 0) (sources base 0 main 0) (Frame.Quartic.Model.capped 0)
    solve B ok L s hL hp hs

include hL hp hs ok in
theorem uniform : UniformQuarticGI ∧ QuarticPolynomialWindow :=
  let h := window main solve L s hL hp hs B ok
  ⟨h.uniform,h.polynomial⟩

end GI.Quartic.Model.Reduced.Installed
