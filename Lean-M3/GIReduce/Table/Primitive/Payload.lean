import GIReduce.Table.Primitive.Automatic
import GIReduce.Table.Primitive.Strategy

/-!
# Paired payloads whose block actions pass the local tests

The computed table solver has no supplied primitive service. Its raw
answer is a list of ambient pairs. Compression on the first coordinate
is valid when that action is faithful. As for the general graph strategy,
the final compression is charged by the implementation overhead.
-/

namespace GI.Graph.Payload

open GI.Faithful GI.Tables GI.Bound

variable {d : ℕ} {p : Parameters} (w : Payload) (h : GammaHat d w.baseGroup)
    (hd : 5 ≤ d) (S : Services p d) (e k : ℕ)

def automatic : w.Items × ℕ :=
  w.viaTables h (Automatic.algorithm (by omega : 1 ≤ d) e k) S

theorem automatic_exact (hc : S.Correct) : listGroup (w.automatic h hd S e k).1 = w.answer :=
  w.viaTables_exact h _ _ (Automatic.correct _ _ _) hc

theorem automatic_reply (hc : S.Correct) (hf : w.FaithfulFirst) :
    let l := w.compress (w.automatic h hd S e k).1
    listGroup l = w.answer ∧ l.length ≤ w.p * w.p :=
  w.compress_answer hf _ (w.automatic_exact h hd S e k hc)

theorem automatic_cost (ha : (w.table h).Available (w.base h) k)
    (hc : S.Correct) (hp : S.Priced) :
    let work := (Automatic.rates e k).viaWork p
    (w.automatic h hd S e k).2 ≤ Budget 1 work.param (4 * work.size) w.encode.length d := by
  let r := Automatic.rates e k
  let sc := Scales.mk d
  have hn : 2 ≤ w.size := le_trans (by decide) w.min_size
  apply w.to_budget (a := r.viaWork p)
  apply le_trans _ (Monomial.plus_eval _ _ sc.F_pos hn)
  apply Nat.add_le_add
  · change _ ≤ sc.F ^ 0 * w.size ^ (15 + r.operation)
    rw [Nat.pow_zero, Nat.one_mul, Nat.pow_add]
    exact Nat.mul_le_mul_right _ (w.prepare_bound h)
  · have hs := Automatic.solve_cost (w.base h) (w.table h) (by omega : 1 ≤ d) e k S hd ha hc hp
    apply le_trans hs
    rw [Monomial.substitute_eval]
    apply Monomial.mono_size
    change _ ≤ sc.F ^ 0 * w.size ^ 14
    rw [Nat.pow_zero, Nat.one_mul]
    exact w.table_size h

end GI.Graph.Payload
