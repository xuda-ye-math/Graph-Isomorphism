import GIMachine.First.Quartic.Projection.Inflation.Solvable.Solver
import Isomorphism.First.Quartic.Projection.Inflation.Linear.Solvable

/-!
# A deterministic solvable singleton on the inflation input

The packet fixes the complete reply, including generator order and
the representative. No extra witness or ordering information is
supplied to the program.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation.Solvable

open GI.RAM.First.Quartic.Inflation.Solvable GI.RAM.QuarticProjection.Inflation.Linear

def leaf (k i : ℕ) : SolvableLeaf k i := solvable k i solver

theorem program :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) (x : SolvableCall) (s : State), Clean k s →
      RunsTo (P k) (s.set 0 x.input) (s.set 0 x.output) (A * (x.input.length+1)^b) :=
  SolvableCall.intrinsic (SolvableCall.answer solver)

theorem output_eq (x y : SolvableCall) (he : x.input = y.input) : x.output = y.output := by
  obtain ⟨_,_,_,run⟩ := program
  let s : State := ⟨fun _ => [],fun _ => false⟩
  obtain ⟨_,hx,_⟩ := run 0 x s (fun _ _ => rfl)
  obtain ⟨_,hy,_⟩ := run 0 y s (fun _ _ => rfl)
  rw [he] at hx
  have h := congrArg (fun t : State => t.reg 0) (hx.halts.unique hy.halts).2
  simpa only [State.set_here] using h

end GI.RAM.QuarticProjection.Inflation.Solvable
