import GIModel.MainStatements
import GIReduce.Graph.Recovery.Rows
import GITheory.Bound.LogSquared.Scale

/-!
# Recovery from a batch of independent witness executions

Each execution starts with fresh memory. This theorem concerns the answers
to those executions and their combined call budget. A RAM wrapper must
still build the words, isolate state between calls and assemble the output.
-/

namespace GI.Recovery
open Gadget

variable {n d : ℕ} {G H : SimpleGraph (Fin n)} {r s : Rows n}
    {p : RAM.Program} {t : ℕ}

/-- Uniform throughout the rectangle of possible query sizes and degrees. -/
def OnBox (p : RAM.Program) (n d t : ℕ) : Prop :=
  ∀ k ≤ 4*n+1, ∀ (A B : SimpleGraph (Fin k)) (w : Bits),
    DegreeBound A (d+3) → DegreeBound B (d+3) → GraphEncoding A B w → Answers p A B w t

def SelfRuns (p : RAM.Program) (r : Rows n) (t : ℕ) (a : Replies G) : Prop :=
  ∀ i y (h : i ≤ y), RAM.RunsIn p (query r i y)
    ((Codec.answer _).put (a i y h).val) t

/-- The result is tied to the actual output words of the same program. -/
def Batch (p : RAM.Program) (G H : SimpleGraph (Fin n)) (r s : Rows n)
    (t : ℕ) (z : FullReply n) : Prop :=
  RAM.RunsIn p (encodeInput r s) ((Codec.answer n).put z.1) t ∧
  (∃ a : Replies G, SelfRuns p r t a ∧ z.2.1 = recover a) ∧
  (∃ b : Replies H, SelfRuns p s t b ∧ z.2.2 = recover b)

theorem OnBox.selfRuns (solve : OnBox p n d t)
    (hr : Presents r G) (hg : DegreeBound G d) :
    ∃ a : Replies G, SelfRuns p r t a := by
  have one (i y : Fin n) : ∃ x : Reply G i y,
      RAM.RunsIn p (query r i y) ((Codec.answer _).put x.val) t := by
    obtain ⟨x,hx,run⟩ := answers_iff.mp (solve _ (order_le i.isLt)
      _ _ _ (numbered_degree _ hg) (numbered_degree _ hg) (query_encodes hr i y))
    exact ⟨⟨x,hx⟩,run⟩
  exact ⟨fun i y _ => (one i y).choose, fun i y _ => (one i y).choose_spec⟩

theorem OnBox.batch (solve : OnBox p n d t) (hr : Presents r G) (hs : Presents s H)
    (hg : DegreeBound G d) (hh : DegreeBound H d) :
    ∃ z, Batch p G H r s t z ∧ FullCorrect G H z := by
  obtain ⟨x,hx,run⟩ := answers_iff.mp (solve n (by omega) G H (encodeInput r s)
    (hg.mono (by omega)) (hh.mono (by omega)) ⟨r,s,hr,hs,rfl⟩)
  obtain ⟨a,ha⟩ := solve.selfRuns hr hg
  obtain ⟨b,hb⟩ := solve.selfRuns hs hh
  exact ⟨_,⟨run,⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩,recover_full hx a b⟩

/-- The cap pays for a full square of slots on each side, including skipped slots. -/
def PricedBatch (p : RAM.Program) (G H : SimpleGraph (Fin n)) (r s : Rows n)
    (cap : ℕ) : Prop :=
  ∃ t z, (1 + 2*n*n) * t ≤ cap ∧ Batch p G H r s t z ∧ FullCorrect G H z

theorem enlarge {A B : SimpleGraph (Fin n)} {w : Bits} {u : ℕ}
    (h : Answers p A B w t) (le : t ≤ u) : Answers p A B w u := by
  obtain ⟨x,hx,c,st,run,out,cost⟩ := answers_iff.mp h
  exact answers_iff.mpr ⟨x,hx,c,st,run,out,cost.trans le⟩

theorem logSquared_batch {a b : ℕ} (solve : ∀ k e (A B : SimpleGraph (Fin k)) w,
    DegreeBound A e → DegreeBound B e → GraphEncoding A B w →
    Answers p A B w (LogSquaredBudget a b k e)) (hr : Presents r G) (hs : Presents s H)
    (hg : DegreeBound G d) (hh : DegreeBound H d) :
    PricedBatch p G H r s (LogSquaredBudget (9*a) (3*b+3) n d) := by
  have box : OnBox p n d (LogSquaredBudget a b (4*n+1) (d+3)) :=
    fun k hk A B w hA hB enc => enlarge (solve k _ A B w hA hB enc)
      (LogSquaredBudget.mono hk le_rfl)
  obtain ⟨z,hz⟩ := box.batch hr hs hg hh
  exact ⟨_,z,LogSquaredBudget.batch _ _ _ _,hz⟩

end GI.Recovery
