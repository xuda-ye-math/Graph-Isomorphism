import Isomorphism.Quartic.Graph.Segments.Queue

/-!
# The lower layer as one control segment

The initial program creates a queue. After the final reply the next
program sees just the original framed layer and the reply stream.
Every child log is included once and every child fee is charged once.
-/

namespace GI.Quartic.Table.Lower.Segments

open GI.RAM GI.RAM.First.Affine GI.RAM.First.Sweep GI.RAM.First.Listed GI.Tables

theorem run {deg k N : ℕ} {r : Rates} {j : Case r} {C : Control.Code} {s : State}
    {I : Block} {start finish : Program} {x w : Bits} (l : List (Task (Request j)))
    (hs : j.Ready deg s) (h₀ : C.low = codeLow deg start)
    (h₁ : C.next = codeNext deg I finish) (hv : ∀ a ∈ l, Valid deg k I j C N a)
    (hx : x.length ≤ N) (hi : (l.flatMap (item ∘ Task.item)).length ≤ N)
    (hy : (l.flatMap Task.reply).length ≤ N) (hl : l.length ≤ N)
    (beginRun : RunsTo start (s.set 0 x)
      (s.set 0 (Control.middle (state x (l.map Task.item) []))) N)
    (endRun : RunsTo finish (s.set 0 (Driver.frame x ++ l.flatMap Task.reply)) (s.set 0 w) N) :
    Control.Moves deg C (j.port k) (s.set 0 (Control.lower x)) (s.set 0 w)
      (l.flatMap Task.log) ((l.map Task.fee).sum + overhead N) := by
  have init := LocalRun.basic (P := j.port k) beginRun
  unfold codeLow at h₀
  rw [← h₀] at init
  have first : Control.Moves deg C (j.port k) _ _ _ _ := Control.lower_run (deg := deg) (c := C) x init
  have loop : Control.Moves deg C (j.port k) _ _ _ _ := queue hs h₁ l hv hx hi [] (by simpa only [List.length_nil,Nat.zero_add] using hy)
  have tail := Control.split_run (P := j.port k)
    (p := Control.split (beginJob deg I) (.basic missing)) (q := .basic finish)
    false (Driver.frame x ++ l.flatMap Task.reply) (LocalRun.basic endRun)
  unfold codeNext at h₁
  rw [← h₁] at tail
  have last : Control.Moves deg C (j.port k) _ _ _ _ := Control.middle_run (deg := deg) (c := C) _ tail
  have full : Control.Moves deg C (j.port k) _ _ _ _ := Segment.append first (Segment.append loop last)
  rw [List.nil_append,List.append_nil] at full
  apply Segment.mono full
  have h := Nat.mul_le_mul_right (stepCost N) hl
  unfold overhead
  omega

end GI.Quartic.Table.Lower.Segments
