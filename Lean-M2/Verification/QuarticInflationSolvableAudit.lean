import GIMachine.Copy
import Isomorphism.First.Quartic.Projection.Inflation.Solvable.Complete

/-!
# Auditing the numbered solvable terminal and singleton program

The final two checks compare full output words for equal inputs.
Both permutation representatives and all generator positions are
included in these words.
-/

namespace GI.Verification.QuarticInflationSolvableAudit

open GI.RAM GI.RAM.First.Quartic.Inflation.Solvable
open GI.RAM.First.Labels (Transform)

theorem machine :
    ∃ (P : ℕ → Program) (A b : ℕ), ∀ (k : ℕ) (X : Job) (s : State), First.high k s →
      RunsTo (P k) (s.set 0 X.packet) (s.set 0 (reply X.act X.solve.answer))
        (A * (X.packet.length + 1)^b) :=
  Job.program

private theorem publish {P : Program} {x y : Bits} {t : ℕ}
    (h : RunsTo P (State.initial x) (State.initial y) t) :
    RunsIn (.seq P (copy 0 1 2)) x y (15 * (x.length + t) + 4) := by
  have len : y.length ≤ x.length + t := Driver.register_length h 0
  have move := copy_exec (State.initial y) (i := 0) (j := 1) (k := 2)
    (by decide) (by decide) (by decide) rfl
  apply (h.seq move.within).application
  · simp [State.initial]
  · change x.length + (1 + t + (13 * y.length + 3)) + y.length ≤ _
    omega

/-- A uniform register-zero transformation can also be run as a standalone
program. The time bound includes the input, the output and the final copy
to register one. -/
private theorem standalone {ι : Type*} {x y : ι → Bits} (h : Transform x y) :
    ∃ (P : Program) (A b : ℕ), ∀ i, RunsIn P (x i) (y i) (A * ((x i).length + 1)^b) := by
  obtain ⟨p,a,k,run⟩ := h.program
  have ht : Formula.Poly (fun n => a * (n + 1)^k) := ⟨a,k,fun _ => le_rfl⟩
  obtain ⟨A,b,hb⟩ := ((Formula.Poly.const 15).mul (Formula.Poly.input.add ht)).add
    (Formula.Poly.const 4)
  refine ⟨.seq (p 0) (copy 0 1 2),A,b,?_⟩
  intro i
  have exec : RunsTo (p 0) (State.initial (x i)) (State.initial (y i))
      (a * ((x i).length + 1)^k) :=
    run 0 i ⟨fun _ => [],fun _ => false⟩ (fun _ _ => rfl)
  exact (publish exec).mono (hb _)

/-- The bit program has no auxiliary input. For every valid packet it
returns the full affine solution coset in register one. The displayed cost
includes both input and output. -/
theorem fixed_program :
    ∃ (P : Program) (A b : ℕ), ∀ X : Job,
      ∃ z : Option (GeneratorCoset X.N.G),
        GI.FiniteAlgebra.Transport.answers z = {g | X.x.f g = X.x.target} ∧
        RunsIn P X.packet (reply X.act z) (A * (X.packet.length + 1)^b) := by
  obtain ⟨P,A,b,run⟩ := standalone Job.transform
  exact ⟨P,A,b,fun X => ⟨X.solve.answer,X.solve.correct,run X⟩⟩

theorem singleton (k i : ℕ) :
    Nonempty (QuarticProjection.Inflation.Linear.SolvableLeaf k i) :=
  ⟨QuarticProjection.Inflation.Solvable.leaf k i⟩

#print axioms Additive.fiber
#print axioms Additive.fullWord
#print axioms Scalar.units
#print axioms Input.scalar
#print axioms Input.restrict
#print axioms Control.runs
#print axioms Control.Level.all
#print axioms solver
#print axioms siteInput
#print axioms siteAnswer
#print axioms machine
#print axioms fixed_program
#print axioms singleton
#print axioms Job.output_eq
#print axioms QuarticProjection.Inflation.Solvable.output_eq

end GI.Verification.QuarticInflationSolvableAudit
