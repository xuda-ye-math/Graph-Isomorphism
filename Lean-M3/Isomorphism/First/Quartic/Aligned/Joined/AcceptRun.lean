import GITheory.FPT.Classification
import GITheory.FPT.Local
import Isomorphism.First.Quartic.Aligned.Joined.EndTest
import GIMachine.Quartic.Aligned.Joined.Acceptance
import GIMachine.Quartic.Aligned.Common.Price

/-!
# Physical return of the common test

On a fixed packet the only subroutine still needed for this branch is
the raw paired comparison. The enclosing block reads its parent header,
projects and translates the answer, and retains precisely the data that
the ordinary subroutine consumes.
-/

noncomputable section

namespace GI.Quartic.Joined

open GI.RAM GI.RAM.QuarticJoined
open GI.RAM.Quartic.Aligned.Common (Call response)
open GI.Bound GI.Simple GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open GI.Faithful.Ordinary.Frame GI.Height GI.Tasks

variable {d a e : ℕ} {j v : Internal d} {F : Frame v} {R : Frame j}
    {p : Monomial} {r : Tables.Rates} {c : Rules}
    (x : F.RowSource) (ord : ExceptionalOrder.{0} d a)
    (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (h : x.Contains true) (A B : (x.presented true).Side)
    (ha : x.Aligned true A) (hb : x.Aligned true B)
    {u : Perm (F.markCount true)} (l : A.Ready B u)
    (hl : (x.joinLate main estimates h A B ha hb).Correct l)
    (scope : R.Raised F p e) (U : Raised.Budget a p e r c j)
    (T : Tables.Reduction r d) (f : R.ShortAnswers c)

variable (root : Bits) (w : Answer (endCall x main estimates h A B ha hb l hl).K)

def comparison : GI.RAM.QuarticJoined.Comparison where
  op := (endCall x main estimates h A B ha hb l hl).decoder
  packet := packet root A B u l.packet
  generators := l.first.generators.map l.packet.C.host.action
  right := present l.packet.C.host l.second
  value := w

def rawResponse := Driver.frame ((data root A B u).ready l) ++
  response (endCall x main estimates h A B ha hb l hl).B.cover w

theorem comparison_wire : (comparison x main estimates h A B ha hb l hl root w).wire =
    rawResponse x main estimates h A B ha hb l hl root w := rfl

theorem comparison_result : (comparison x main estimates h A B ha hb l hl root w).result =
    retained l.packet.C.host ((data root A B u).ready l)
      ((endCall x main estimates h A B ha hb l hl).decode w) := rfl

private theorem framed_bound (ready raw : Bits) (s n : ℕ)
    (hr : ready.length ≤ 71*(root.length+s+n+2)^5)
    (hw : raw.length ≤ cosetBound ((s+n)+(s+n))+1) :
    (Driver.frame ready ++ raw).length + 1 ≤ 177*(root.length+s+n+2)^5 := by
  let b := root.length+s+n+2
  have h' : cosetBound ((s+n)+(s+n)) ≤ 32*b^5 := by
    have h' := (coset_bound ((s+n)+(s+n))).trans
      (Nat.pow_le_pow_left (show s+n+(s+n)+2 ≤ 2*b by unfold b; omega) 5)
    rw [Nat.mul_pow] at h'
    exact h'
  have hpos : 1 ≤ b^5 := Nat.one_le_pow _ _ (by unfold b; omega)
  rw [List.length_append,Driver.frame_length]
  dsimp only [b] at h' hpos
  omega

theorem raw_bound (hw : Tables.Compact ((F.degree+F.markCount true)+(F.degree+F.markCount true)) w) :
    (rawResponse x main estimates h A B ha hb l hl root w).length + 1 ≤
      177*(root.length+F.degree+F.markCount true+2)^5 :=
  framed_bound root _ _ F.degree (F.markCount true)
    (((data_bound root A B u).2 l).trans (ready_bound _ _ _))
    (GI.RAM.Quartic.Aligned.Common.response_length
      (endCall x main estimates h A B ha hb l hl).B.cover w hw)

def acceptCost (op : Acceptance) (s n : ℕ) :=
  op.factor*(177*(root.length+s+n+2)^5)^op.power

def acceptBlock (K : ℕ) (M : Block) (op : Acceptance) :=
  Block.seq M (.basic (op.code K))

variable {K : ℕ} {E X : Type*} {b : Bus K E X (R.Request c)}
    {cost : ℕ} {M : Block} (op : Acceptance)

theorem after_decode {α β : Type} {q : R.ShortProgram c α} {z : R.ShortProgram c β}
    {decode : α → β} {before : Bits} {middle : α → Bits} {last : β → Bits}
    {code : Program} {fee : ℕ}
    (he : z = q.bind fun w => .done (decode w))
    (run : ValidShort f q → b.Runs M before (middle (q.run f)) (q.requests f) cost)
    (next : ∀ s, First.high K s → RunsTo code (s.set 0 (middle (q.run f)))
      (s.set 0 (last (decode (q.run f)))) fee) :
    ValidShort f z → b.Runs (.seq M (.basic code)) before (last (z.run f)) (z.requests f)
      (1+cost+fee) := by
  subst z
  simp only [ValidShort,Query.requests_bind,Query.requests,List.append_nil,Query.run_bind,Query.run]
  intro hv
  have hy := (run hv).seq (b.basic next)
  rw [List.append_nil] at hy
  exact hy

set_option maxHeartbeats 600000 in
theorem accept_run
    (run :
      let q := checkedPair x ord main estimates h A B ha hb l hl scope U T
      ValidShort f q →
      b.Runs M ((data root A B u).ready l)
        (rawResponse x main estimates h A B ha hb l hl root (q.run f)) (q.requests f) cost) :
    let q := (x.commonTrial ord main estimates h B hb l.packet.C l.first l.second).solve
      ord scope U T
    ValidShort f q →
    b.Runs (acceptBlock K M op) ((data root A B u).ready l)
      (retained l.packet.C.host ((data root A B u).ready l) (q.run f)) (q.requests f)
      (1+cost+acceptCost root op F.degree (F.markCount true)) := by
  let q := checkedPair x ord main estimates h A B ha hb l hl scope U T
  let v := comparison x main estimates h A B ha hb l hl root (q.run f)
  have hh := raw_bound x main estimates h A B ha hb l hl root (q.run f)
    (checkedPair_short x ord main estimates h A B ha hb l hl scope U T f)
  exact after_decode f (q := q) (middle := rawResponse x main estimates h A B ha hb l hl root)
    (last := retained l.packet.C.host ((data root A B u).ready l)) (code := op.code K)
    (fee := acceptCost root op F.degree (F.markCount true))
    (decode := (endCall x main estimates h A B ha hb l hl).decode)
    (checkedPair_eq x ord main estimates h A B ha hb l hl scope U T) run
    (fun s hs => (op.run K v s hs).mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _)))

end GI.Quartic.Joined
