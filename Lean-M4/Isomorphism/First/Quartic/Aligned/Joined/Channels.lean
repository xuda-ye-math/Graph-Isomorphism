import Isomorphism.First.Quartic.Aligned.Joined.Bus
import Isomorphism.First.Alternative.Candidate.Source.Layout

/-!
# Physical channels for both quartic passes

The initial call has an empty saved word. Inside a second pass,
the saved word may have arbitrary length. Neither the initial
parent degree nor this word changes across the controller.
-/

namespace GI.Quartic.Joined

open GI.RAM
open GI.Graph.FirstPlans.Alternative.Candidate (buffer)
open GI.Graph.FirstPlans.Alternative.Candidate.Source
  (Channel Context Eval Stores live live_clean plain_free parent)

variable {k d : ℕ} {L X : Type*} (n : ℕ) (saved : Bits)

def keep (v : Bits) : Stores (Context k d) :=
  fun a => (live n v a).set (buffer k).saved saved

theorem keep_empty (v : Bits) : keep (k := k) (d := d) n [] v = live n v := by
  funext a
  have e : (live n v a).reg (buffer k).saved = [] := by
    rw [live,State.set_other _ (show (buffer k).saved ≠ parent k by
      change 29+k ≠ 31+k
      omega)]
    exact plain_free a _ _ le_rfl
  rw [keep,← e,State.set_id]

theorem keep_write (a : Context k d) (v : Bits) :
    (keep n saved [] a).set 0 v = keep n saved v a := by
  change ((((a.base.set 0 []).set 28 a.tail).set (parent k) (ones n)).set
    (29+k) saved).set 0 v = (((a.base.set 0 v).set 28 a.tail).set (parent k) (ones n)).set
    (29+k) saved
  rw [State.swap_set _ (show 29+k ≠ 0 by omega),
    State.swap_set _ (show parent k ≠ 0 by unfold parent; omega),
    State.swap_set _ (by decide : 28 ≠ 0),State.set_set]

variable (C : Channel X (Context k d)) (stop : C.stop = (buffer k).temp)

def physical (stop : C.stop = (buffer k).temp) (log : L → List X) (fee : L → ℕ) :
    Bus (2+k) (Context k d) X L where
  channel := C
  base := keep n saved []
  free a i hi := by
    rw [keep,State.set_other _ (show i ≠ (buffer k).saved by change i ≠ 29+k; omega),
      live,State.set_other _ (show i ≠ parent k by unfold parent; omega)]
    exact plain_free a _ i (by omega)
  clean v a := by
    change ((keep n saved [] a).set 0 v).reg C.stop = []
    rw [keep_write,keep,stop,State.set_other _ (buffer k).saved_temp.symm]
    exact live_clean a _ _
  trace := log
  cost := fee

variable {n saved C} {log : L → List X} {fee : L → ℕ} {P : Block} {a b : Bits}
    {visit : List L} {cost : ℕ}

theorem physical_eval (h : (physical n saved C stop log fee).Runs P a b visit cost) :
    ∃ t, Eval C P (keep n saved a) (keep n saved b) (visit.flatMap log) t ∧
      t ≤ cost + (visit.map fee).sum := by
  have e (u : Bits) : (physical n saved C stop log fee).slot u = keep n saved u :=
    funext fun i => keep_write n saved i u
  obtain ⟨t,he,ht⟩ := h
  rw [e,e] at he
  exact ⟨t,he,ht⟩

theorem first_eval (h : (physical n [] C stop log fee).Runs P a b visit cost) :
    ∃ t, Eval C P (live n a) (live n b) (visit.flatMap log) t ∧
      t ≤ cost + (visit.map fee).sum := by
  have he := physical_eval stop h
  rw [keep_empty,keep_empty] at he
  exact he

end GI.Quartic.Joined
