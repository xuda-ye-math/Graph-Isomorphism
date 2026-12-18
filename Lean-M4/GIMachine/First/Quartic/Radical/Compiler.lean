import GIMachine.First.Quartic.Radical.Batch
import GIMachine.First.Quartic.Radical.Launch
import GIMachine.First.Labels.Transform

/-!
# Producing and sizing the listed header

The program used by the lower stack starts with a prepared packet.
To bound the length of the header, compile the same formula together
with preparation. The latter input has exactly the reserved size plus
a fixed margin. Both programs are independent of the table and degree.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Labels

open GI.Tables Formula

variable (r : Rates)

def build : Level.Routine (fun z : Job => z.source r) (fun z => z.header r) :=
  Level.compile (header r id (Restrict.input _))

def program := (build r).code

def direct : Level.Routine (fun z : Job => z.y.input) (fun z => z.header r) :=
  Level.compile (header r id
    (single_subst Job.y (Request.output_word r) (Restrict.input _)))

def factor := (1 + (direct r).A) * 10 ^ ((direct r).b + 1)

def power := (direct r).b + 1

theorem length (z : Job) :
    (z.header r).length ≤ factor r * (Launch.width z.y) ^ power r := by
  let s : State := ⟨fun _ => [],fun _ => false⟩
  have he := Driver.register_length ((direct r).run 0 z (s.set 0 z.y.input)
    (fun i hi => State.set_other s (show i ≠ 0 by omega) z.y.input) (State.set_here ..)) 0
  rw [State.set_here,State.set_here] at he
  apply le_trans he
  rw [factor,power,Nat.mul_assoc,← Nat.mul_pow,Nat.add_mul,Nat.one_mul]
  have hv : z.y.input.length + 1 ≤ 10 * Launch.width z.y := by
    rw [Request.input_length,Launch.width]
    omega
  have hp : 0 < 10 * Launch.width z.y := lt_of_lt_of_le (Nat.succ_pos _) hv
  exact Nat.add_le_add ((Nat.le_succ _).trans
    (hv.trans (Nat.le_self_pow (Nat.succ_ne_zero _) _))) (Cap.scale hv hp (Nat.le_succ _))

end GI.RAM.First.Quartic.Labels
