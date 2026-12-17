import Isomorphism.Quartic.Graph.Lower.Allowance
import Isomorphism.Quartic.Graph.Segments.Result

/-!
# Running the queued sweep

Both compiled routines reuse the same empty bank. Register growth
during the first routine bounds the number and total size of the
jobs. The proof uses the same allowance at each recursive return.
-/

noncomputable section

namespace GI.Quartic.Table.Lower.Round

open GI.RAM GI.RAM.First GI.RAM.First.Affine GI.RAM.First.Listed GI.Tables

variable {r : Rates} (H : Header r) {deg k : ℕ} (I : ImposeBlock deg k r)
    (a : Round r) {s : State} (hs : a.j.Ready deg s)

def low (deg : ℕ) := Segments.codeLow deg ((start H).code (deg + 14))

def next := Segments.codeNext deg I.code ((finish H).code (deg + 14))

include hs

private theorem execute {u v : Round r → Bits} (K : Level.Routine u v) :
    RunsTo (K.code (deg + 14)) (s.set 0 (u a)) (s.set 0 (v a)) (K.A * ((u a).length + 1)^K.b) := by
  have hh : high (deg + 14) (s.set 0 (u a)) := fun i hi => by
    rw [State.set_other _ (show i ≠ 0 by omega)]
    exact hs.1.1 i (.inr hi)
  have h := K.run _ a _ hh (State.set_here ..)
  rwa [State.set_set] at h

theorem begin_run : RunsTo ((start H).code (deg + 14)) (s.set 0 (a.input H))
    (s.set 0 (a.waiting H)) ((start H).A * Case.budget H a.j.M ^ (start H).b) :=
  (a.execute hs (start H)).mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (a.source_length H) _))

theorem waiting_length : (a.waiting H).length ≤ capacity H a.j.M := by
  have h := Driver.register_length (a.begin_run H hs) 0
  rw [State.set_here, State.set_here] at h
  exact h.trans (Nat.add_le_add_right ((Nat.le_succ _).trans (a.source_length H)) _)

theorem start_run (E F : ℕ) : RunsTo ((start H).code (deg + 14)) (s.set 0 (a.input H))
    (s.set 0 (Control.middle (Segments.state (a.input H)
      ((a.tasks H E F).map Segments.Task.item) []))) (allowance H a.j.M) := by
  rw [tasks_items]
  exact (a.begin_run H hs).mono ((Nat.le_add_left _ _).trans (capacity_le H _))

theorem finish_run (E F : ℕ) : RunsTo ((finish H).code (deg + 14))
    (s.set 0 (Driver.frame (a.input H) ++ (a.tasks H E F).flatMap Segments.Task.reply))
    (s.set 0 (a.continueAt H)) (allowance H a.j.M) := by
  rw [tasks_reply]
  have h := a.returned_length H (a.waiting_length H hs)
  exact (a.execute hs (finish H)).mono
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)).trans (Nat.le_add_left _ _))

variable {C : Control.Code} {F : ℕ}

theorem scheduled (h₀ : C.low = low H deg) (h₁ : C.next = next H I)
    (tail : a.j.Executes deg k H C F a.U a.xs a.D) :
    Control.Moves deg C (a.j.port k) (s.set 0 (Control.lower (a.input H)))
      (s.set 0 (a.continueAt H)) (a.sweep.requests a.j.g)
      (price H I a.j.M + F * a.sweep.localCost a.j.g) := by
  let E := payment I a.j.M
  let N := allowance H a.j.M
  let l := a.tasks H E F
  have bound := a.waiting_length H hs
  have len := a.count_le H E F bound
  have charge : I.A * a.j.N ^ I.b ≤ E :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a.j.reserve_le _)
  have req : ((a.tasks H E F).flatMap Segments.Task.reply).length ≤ N :=
    (a.replies_length H E F bound).trans
      ((Nat.mul_le_mul_right _ (Nat.le_add_left _ 2)).trans (response_le H _))
  have h : Control.Moves deg C (a.j.port k) (s.set 0 (Control.lower (a.input H)))
      (s.set 0 (a.continueAt H)) (l.flatMap Segments.Task.log)
      ((l.map Segments.Task.fee).sum + Segments.overhead N) :=
    Segments.run l hs h₀ h₁ (a.tasks_valid H E F I (budget_le H _) charge tail)
      ((Nat.le_succ _).trans ((a.source_length H).trans (budget_le H _)))
      ((a.items_length H E F bound).trans (capacity_le H _)) req (len.trans (capacity_le H _))
      (a.start_run H hs E F) (a.finish_run H hs E F)
  have fee : (l.map Segments.Task.fee).sum + Segments.overhead N ≤
      price H I a.j.M + F * a.sweep.localCost a.j.g := by
    have h₁ := a.tasks_fee H E F
    have h₂ := Nat.mul_le_mul_right E len
    change _ ≤ capacity H a.j.M * E + Segments.overhead N + _
    unfold l
    omega
  unfold l at h
  rw [tasks_log] at h
  intro _ _ _ cont
  exact Segment.mono h fee cont

end GI.Quartic.Table.Lower.Round
