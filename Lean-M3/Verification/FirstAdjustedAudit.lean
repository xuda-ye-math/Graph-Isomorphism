import Isomorphism.First.Caller.Adjusted.Wrapper

/-!
# Checking the stabilizer adapter and its composition

A three-cycle and a transposition distinguish both inverse direction
and multiplication order. The repeated generators test preservation
of the full counted prefix. The block check includes the original
dialogue and its ordered transcript without any additional calls.
-/

namespace GI.Verification.FirstAdjustedAudit

open GI.RAM GI.Tables GI.RAM.First.Adjusted GI.Graph.FirstPlans.Frame.Layers

def cycle : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

def transposition : Equiv.Perm (Fin 3) := Equiv.swap 0 1

set_option maxRecDepth 8192 in
theorem directions :
    let u := (Codec.permutation 3).put cycle
    let z : GeneratorCoset (Equiv.Perm (Fin 3)) := ⟨[cycle,cycle],transposition⟩
    let v := First.Meet.tag (some z)
    let w := shift true 3 u v
    First.Align.atShift 3 w.tail 0 = 2 ∧ First.Align.countAt w.tail = 2 ∧
      shift false 3 u w = v ∧ shift true 3 u [false] = [false] := by
  decide

theorem wrapper {a deg k : ℕ} {r : Rates}
    {M : GI.Graph.FirstPlans.Frame.Orbits.Services r a} (B : AdjustedBlock deg k M) :
    ∃ C : ResidualBlock deg k M, C.code = AdjustedBlock.program deg B.code :=
  ⟨B.residual, B.residual_code⟩

#print axioms directions
#print axioms Fixed.Scope.read_project
#print axioms Fixed.Scope.send_project
#print axioms of_scope
#print axioms reduced_word
#print axioms shift_eq
#print axioms adjusted_word
#print axioms Forward.program_exists
#print axioms Back.program_exists
#print axioms Adjust.down_output
#print axioms Adjust.up_output
#print axioms adjust
#print axioms AdjustedBlock.residual
#print axioms wrapper

end GI.Verification.FirstAdjustedAudit

