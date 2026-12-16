import Isomorphism.First.Quartic.Aligned.Joined.Physical
import Isomorphism.First.Quartic.Aligned.Joined.Channels

/-!
# Verification of the joined comparison on the bit-register machine

The complete evaluation statement uses the actual expanded stage.
The fixed programs perform packet normalization, round preparation,
strict descent, and both return transformations. Five raw subroutine
contracts remain explicit.
-/

namespace GI.Verification.QuarticJoinedRAMAudit

open GI.RAM GI.RAM.QuarticJoined GI.Quartic.Joined

def sample (left right : ℕ) : Choice :=
  ⟨3,left,right,[true],[false],[true,false]⟩

example : Choice.decideRanks [false] = [false,false] := by decide

example : Choice.decideRanks (sample 2 1).wire = [true,true] := by
  rw [Choice.decideRanks_wire]
  decide

example : Choice.decideRanks (sample 3 2).wire = [true,false] := by
  rw [Choice.decideRanks_wire]
  decide

example : Choice.decideRanks (sample 3 3).wire = [false,true,true,false] := by
  rw [Choice.decideRanks_wire]
  decide

theorem uniform : Nonempty (Router × Acceptance × Diagonal.Rebuild) := by
  obtain ⟨r⟩ := router_exists
  obtain ⟨a⟩ := acceptance_exists
  obtain ⟨d⟩ := Diagonal.rebuild_exists
  exact ⟨r,a,d⟩

#print axioms uniform
#print axioms Choice.decideRanks_wire
#print axioms Wire.decide_turn
#print axioms ranks_bound
#print axioms Diagonal.restore_exact
#print axioms Diagonal.Decoder.realize
#print axioms Diagonal.Rebuild.realize
#print axioms Comparison.result_word
#print axioms physical_eval
#print axioms first_eval
#print axioms loop_run
#print axioms Checks.run
#print axioms Start.begin_run
#print axioms fixed_run
#print axioms checkedPair_eq
#print axioms accept_run
#print axioms meeting_compact
#print axioms restored_run
#print axioms RawEnd.components
#print axioms Components.run
#print axioms runCost_le
#print axioms Components.eval
#print axioms AtStage.eval
#print axioms strict_candidate
#print axioms take_word
#print axioms Layout.kernel_eq
#print axioms Layout.rows_word
#print axioms Layout.total_word
#print axioms Layout.normalizer_exists
#print axioms Layout.select_eq
#print axioms Layout.preparation_exists
#print axioms Layout.programs_exist
#print axioms GI.Quartic.Joined.normalize
#print axioms prepare
#print axioms controller_exists
#print axioms raw_components
#print axioms allowance_le
#print axioms control_le
#print axioms physical_solver

end GI.Verification.QuarticJoinedRAMAudit
