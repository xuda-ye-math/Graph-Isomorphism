import Isomorphism.Quartic.Graph.Table
import GIReduce.Table.ViaTables
import GIReduce.Graph.Compress

/-!
# Solving the paired stabilizer by one compatible table

The row action is the second projection on the generated subgroup.
Numbering on the disjoint union keeps both actions. Preparation and
projection are charged in addition to all visits to the table solver.
-/

namespace GI.Quartic.Table

open GI.Bound GI.Faithful GI.Tables

variable {d a b : ℕ} {r : Rates} {p : Prices}
    (T : Reduction r d) (solve : ∀ x : Faithful.Input d, Result x.Reply) (e : ℕ)
    (w : Graph.Payload) (h : GammaHat d w.baseGroup)

def packet : w.Items × ℕ :=
  let z := execute T solve e (w.base h) (w.table h)
  (w.ambient z.answer, w.prepareUnits h * w.size ^ e + z.tree.cost)

theorem packet_correct (ht : T.Correct)
    (correct : ∀ x : Faithful.Input d, x.Good (solve x).answer) :
    listGroup (packet T solve e w h).1 = w.answer ∧
      (packet T solve e w h).1.length ≤ (w.p + w.x) ^ 2 := by
  have exactTable := execute_correct T solve e (w.base h) (w.table h) ht correct
  exact ⟨w.ambient_exact h exactTable, w.ambient_length h exactTable⟩

theorem packet_compressed (hf : w.FaithfulFirst) (ht : T.Correct)
    (correct : ∀ x : Faithful.Input d, x.Good (solve x).answer) :
    let xs := w.compress (packet T solve e w h).1
    listGroup xs = w.answer ∧ xs.length ≤ w.p * w.p :=
  w.compress_answer hf _ (packet_correct T solve e w h ht correct).1

def packetPrice (p : Prices) (a b e : ℕ) : Monomial :=
  Monomial.plus ⟨0, 15 + e⟩ ((tablePrice p a b e).substitute ⟨0, 14⟩)

theorem packet_price (ht : Metered T p)
    (price : ∀ x, (solve x).tree.cost ≤ QuarticBudget 1 a b x.degree d) :
    (packet T solve e w h).2 ≤ (packetPrice p a b e).eval (workScale d) w.size := by
  have hN : 2 ≤ w.size := (by decide : 2 ≤ 16).trans w.min_size
  apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) hN)
  apply Nat.add_le_add
  · change _ ≤ workScale d ^ 0 * w.size ^ (15 + e)
    rw [Nat.pow_zero, Nat.one_mul, Nat.pow_add]
    exact Nat.mul_le_mul_right _ (w.prepare_bound h)
  · apply le_trans (execute_price T solve e (w.base h) (w.table h) ht price)
    rw [Monomial.substitute_eval]
    apply Monomial.mono_size
    change _ ≤ workScale d ^ 0 * w.size ^ 14
    rw [Nat.pow_zero, Nat.one_mul]
    exact w.table_size h

/-- The size in the final fee is the length of the encoded graph request. -/
theorem packet_budget (ht : Metered T p)
    (price : ∀ x, (solve x).tree.cost ≤ QuarticBudget 1 a b x.degree d) :
    let m := packetPrice p a b e
    (packet T solve e w h).2 ≤ QuarticBudget 1 m.param (4 * m.size) w.encode.length d := by
  intro m
  apply le_trans (packet_price T solve e w h ht price)
  rw [QuarticBudget, Nat.one_mul, Nat.mul_comm m.param, Nat.pow_mul,
    Nat.pow_mul (w.encode.length + 2)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w.raw_size _)

end GI.Quartic.Table
