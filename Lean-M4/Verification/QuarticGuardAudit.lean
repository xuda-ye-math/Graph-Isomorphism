import Isomorphism.First.Quartic.Guard.Entry
import Isomorphism.First.Quartic.Guard.Route

/-!
# Execution checks for the quartic entry and candidate guards

The two continuations push distinct bits into register 27. The evaluator
returns the initial state with precisely that bit added. The underlying
state, memory, packet suffix, saved continuation and stack are arbitrary.
-/

namespace GI.Verification.QuarticGuardAudit

open GI.RAM GI.RAM.QuarticGuard GI.Quartic

/-- Set only the packet, parameter and standard scratch registers. -/
def input (u : State) (n d : ℕ) (w : Bits) : State :=
  ⟨fun i => if i = 0 then Codec.nat.put n ++ w else if i = 26 then Codec.nat.put d
    else if 1 ≤ i ∧ i ≤ 25 then [] else u.reg i, u.mem⟩

private theorem scratch (u : State) (n d : ℕ) (w : Bits) :
    ∀ i, 1 ≤ i → i ≤ 25 → (input u n d w).reg i = [] := by
  intro i hi hj
  simp [input,show i ≠ 0 by omega,show i ≠ 26 by omega,hi,hj]

/-- Use the literal evaluator with the proved fuel. The cost and the
complete final state are both observed. -/
def records (p : Program) (s : State) (b : Bool) (fuel : ℕ) : Prop :=
  ∃ c ≤ fuel, RAM.run fuel ⟨[p],s⟩ = some (c,s.set 27 (b :: s.reg 27))

private theorem checked {p : Program} {s : State} {b : Bool} {N : ℕ}
    (h : RunsTo p s (s.set 27 (b :: s.reg 27)) N) : records p s b N := by
  obtain ⟨c,he,hc⟩ := h
  exact ⟨c,hc,he.halts.run_eq N hc⟩

def entry : Program := select (.op (.push 27 true)) (.op (.push 27 false))

theorem entry_flag (u : State) (w : Bits) (n d : ℕ) :
    records entry (input u n d w) (decide (n+2 ≤ 2^(d^2))) (200*(n+2+d)^2 + 1) := by
  apply checked
  apply select_run n d w rfl rfl (scratch u n d w)
  unfold requestScale
  split
  · rename_i h
    rw [decide_eq_true h]
    exact (Executes.op _ (.push 27 true)).within
  · rename_i h
    rw [decide_eq_false h]
    exact (Executes.op _ (.push 27 false)).within

theorem entry_boundary (u : State) (w : Bits) :
    let check := fun n b => records entry (input u n 5 w) b (200*(n+2+5)^2 + 1)
    check 0 true ∧ check 1 true ∧
      check (2^25-2) true ∧ check (2^25-1) false :=
  ⟨entry_flag u w 0 5,entry_flag u w 1 5,entry_flag u w (2^25-2) 5,
    entry_flag u w (2^25-1) 5⟩

def proposal (k : ℕ) : Program :=
  WindowGuard.test k (.op (.push 27 true)) (.op (.push 27 false))

theorem proposal_flag (u : State) (w rest : Bits) (k n v N : ℕ)
    (hl : 2^25 < n+2) (hn : n+1 ≤ N) (hv : v+1 ≤ N) :
    records (proposal k) (input (u.set (29+k) (Codec.nat.put n ++ rest)) v 5 w)
      (decide (v^4 ≤ n^3)) (236*N^4 + 1) := by
  apply checked
  have h : requestScale 5 < n+2 := hl
  apply candidate_run k n v N w rest (by decide : 5 ≤ 5) h hn hv _ rfl (scratch _ _ _ _)
  · simp only [← candidate_iff (by decide : 5 ≤ 5) h v]
    split
    · rename_i he
      rw [decide_eq_true he]
      exact (Executes.op _ (.push 27 true)).within
    · rename_i he
      rw [decide_eq_false he]
      exact (Executes.op _ (.push 27 false)).within
  · simp [input,show 29+k ≠ 26 by omega,show ¬ 29+k ≤ 25 by omega]

theorem proposal_boundary (u : State) (w rest : Bits) (k : ℕ) :
    let parent := u.set (29+k) (Codec.nat.put (2^28) ++ rest)
    let check := fun v b => records (proposal k) (input parent v 5 w) b (236*(2^28+1)^4 + 1)
    check (2^21) true ∧ check (2^21+1) false :=
  ⟨proposal_flag u w rest k (2^28) (2^21) (2^28+1) (by decide) le_rfl (by decide),
    proposal_flag u w rest k (2^28) (2^21+1) (2^28+1) (by decide) le_rfl (by decide)⟩

example (finish : Program) (B : RAM.Driver.Code) :
    (dispatch finish B).resume = B.resume := rfl

#print axioms parameter_run
#print axioms threshold
#print axioms select_run_of_clean
#print axioms select_run
#print axioms entry_iff
#print axioms candidate_iff
#print axioms candidate_run
#print axioms enter
#print axioms small_intervals
#print axioms large_intervals
#print axioms entry_boundary
#print axioms proposal_boundary

end GI.Verification.QuarticGuardAudit
