import Isomorphism.First.Quartic.LowerOps.Next
import Isomorphism.First.Quartic.Tables.Sizes

/-!
# One polynomial allowance for a lower call and its return

The size parameter contains the original reserve and the exact length
of the initial traversal record. The fit condition controls the suffix
of the chief series. No bound on the number of abstract tree nodes or
the order of the ambient group is used.
-/

namespace GI.Quartic.Table.Lower.Case

open GI.Graph.FirstPlans.Frame.Layers GI.RAM GI.RAM.Formula
open GI.Tables GI.Tables.Fixed

variable {r : Rates} (H : Header r)

def budget (M : ℕ) := Upper.inputCap H M + (Upper.cap M + 1)^5 + (6 * M + 32)

theorem budget_poly : Poly (budget H) :=
  ((Upper.input_poly H).add (First.Stage.power (Upper.cap_poly.add (Poly.const 1)) 5)).add
    (((Poly.const 6).mul Poly.input).add (Poly.const 32))

theorem budget_bound :
    ∃ A b : ℕ, ∀ M, 1 ≤ M → budget H M ≤ A * M ^ b := by
  obtain ⟨a,b,h⟩ := budget_poly H
  refine ⟨a * 2 ^ b, b, fun m hm => (h m).trans ?_⟩
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

variable (j : Case r) {n : ℕ}

theorem reserve_le : j.N ≤ j.M := by unfold M; omega

theorem M_pos : 1 ≤ j.M := j.nonzero.trans_le j.reserve_le

theorem M_le : j.M ≤ budget H j.M := by unfold budget; omega

private theorem cap_le : Upper.cap j.N ≤ Upper.cap j.M := by
  have := j.reserve_le
  unfold Upper.cap
  gcongr

theorem answer_length (z : Answer j.x.acting) (hz : Compact j.w.p z) :
    (j.answer z).length + 1 ≤ budget H j.M := by
  have h : (j.answer z).length ≤ (j.w.p + 2)^5 :=
    First.Meet.tag_length _ (First.Meet.projected_compact j.x.scope.base.action z hz)
  have hp := (Upper.degree j).trans (cap_le j)
  have he := h.trans (Nat.pow_le_pow_left (by omega : j.w.p + 2 ≤ Upper.cap j.M + 1) 5)
  unfold budget
  omega

private theorem header_input (ρ : j.Action n) (c : j.Grid n) (hn : n ≤ j.size ^ 4)
    (hc : SmallCells j.w.p c) :
    (H.input j.hd j.x ρ c).length ≤ Upper.inputCap H j.M := by
  refine (Upper.input H j ρ c hn hc).trans ?_
  have hh := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left H.A (Nat.pow_le_pow_left j.reserve_le H.b))
  exact Nat.add_le_add (Nat.add_le_add_right hh 1) (Nat.pow_le_pow_left (cap_le j) 14)

private theorem layer_room (B : Node j.image) (xs : j.Path) (ρ : j.Action n) (c : j.Grid n)
    (fit : j.Fits B xs) (hn : n ≤ j.size ^ 4) (hc : SmallCells j.w.p c) :
    (j.layer H B xs ρ c).length + 4 ≤ budget H j.M := by
  have hu := header_input H j ρ c hn hc
  have hx : (adjustOutput j.x).length ≤ j.N := by unfold N Quartic.reserve; omega
  have hb := j.rows.trans j.bound
  have hm := j.reserve_le
  have hs : (j.endpoints B xs).length ≤ j.M := by unfold Fits at fit; unfold M; omega
  rw [Header.input, List.length_append] at hu
  simp only [layer, Driver.frame_word, List.length_append, Codec.nat_length, budget]
  omega

theorem layer_length (B : Node j.image) (xs : j.Path) (ρ : j.Action n) (c : j.Grid n)
    (fit : j.Fits B xs) (hn : n ≤ j.size ^ 4) (hc : SmallCells j.w.p c) :
    (j.layer H B xs ρ c).length + 1 ≤ budget H j.M :=
  (Nat.add_le_add_left (by decide : 1 ≤ 4) _).trans (layer_room H j B xs ρ c fit hn hc)

theorem input_length (B : Node j.image) (xs : j.Path) (ρ : j.Action n) (c : j.Grid n)
    (fit : j.Fits B xs) (hn : n ≤ j.size ^ 4) (hc : SmallCells j.w.p c) :
    (j.input H B xs ρ c).length + 1 ≤ budget H j.M := by
  cases xs with
  | nil =>
    have hu := header_input H j ρ c hn hc
    change (H.input j.hd j.x ρ c).length + 4 ≤ _
    unfold budget
    omega
  | cons y ys => exact layer_room H j B (y :: ys) ρ c fit hn hc

end GI.Quartic.Table.Lower.Case
