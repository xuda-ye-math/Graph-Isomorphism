import GIReduce.Auxiliary.Normalization.Start

/-!
# A uniform count of nodes in one phase

This count includes the initial coloring, repeated restrictions and
all calls on normalized products. It is independent of which proper
subcosets the procedure returns.
-/

namespace GI.Auxiliary.Normalization

open Equiv GI.Tables.Subset

variable {G X : Type} [Group G] [DecidableEq G] [Fintype X] [DecidableEq X]
  {π : G →* Perm X} {s : ℕ} {f : Frame π s}

def scale (n : ℕ) := n * loglogUp n

theorem scale_le (n : ℕ) : n ≤ scale n :=
  Nat.le_mul_of_pos_right _ (by unfold loglogUp; omega)

theorem initial_fee (n : ℕ) : bits n * n = 3*scale n := by
  rw [bits,scale,mul_assoc,mul_comm (loglogUp n)]

omit [DecidableEq G] [Fintype X] in
theorem frame_fee (x : Frame π s) : x.budget ≤ 112 * scale s := by
  have h := x.cap
  rw [add_mul,mul_assoc,initial_fee] at h
  have hs := scale_le s
  omega

theorem overhead {b l n : ℕ} (hb : b ≤ 112 * scale n) (hl : l ≤ n*n) :
    b+l+1 ≤ 2^(7+3*scale n) := by
  have hn := scale_le n
  have hp : n+1 ≤ 2^scale n := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by decide) hn)
  have ha : b+1 ≤ 2^7 * 2^scale n := by
    have hs : scale n < 2^scale n := Nat.lt_two_pow_self
    omega
  have hc : b+l+1 ≤ (b+1)*((n+1)*(n+1)) := by
    have hm : b+1 ≤ (b+1)*(n+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hk : n*n ≤ (b+1)*((n+1)*n) :=
      (Nat.mul_le_mul_right n (Nat.le_succ _)).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    rw [mul_add (n+1),mul_one,mul_add (b+1)]
    omega
  refine (hc.trans (Nat.mul_le_mul ha (Nat.mul_le_mul hp hp))).trans ?_
  rw [← pow_add,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

namespace Data

variable (D : Data π) (l : List G) (hl : listGroup l = ⊤)
  {T : Set G} (a : Selector π (Fintype.card X)) (r : Procedure π (Fintype.card X) T)

local notation "n" => Fintype.card X

include D in
omit [DecidableEq G] [DecidableEq X] in
theorem group_log (K : Subgroup G) : Nat.log 2 (Nat.card K) ≤ n*n := by
  have := D.finite
  have h : Nat.card K ≤ 2^(n*n) := (Subgroup.card_le_card_group K).trans
    (D.order.trans (factorial_bound Nat.lt_two_pow_self.le))
  exact (Nat.log_mono_right h).trans_eq (Nat.log_pow (by decide) _)

theorem one_bound (x : Path π n) : visits D a r x ≤ 2^(7+115*scale n) := by
  have h := frame_fee x.frame
  refine (visits_bound _ _ _ x).trans ((Nat.mul_le_mul
    (overhead h (D.group_log x.frame.K)) le_rfl).trans ?_)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem nodes_bound : D.nodes l hl a r ≤ 2^(8+118*scale n) := by
  let m := 2^(7+115*scale n)
  have hs : ((D.starts l hl).map (visits D a r)).sum ≤ 2^(7+118*scale n) := by
    have hx : ((D.starts l hl).map (visits D a r)).sum ≤
        ((D.starts l hl).map (fun _ => m)).sum :=
      List.sum_le_sum fun x _ => D.one_bound a r x
    rw [List.map_const', List.sum_replicate,smul_eq_mul] at hx
    refine hx.trans ((Nat.mul_le_mul_right _ (D.first_count l hl)).trans ?_)
    unfold m
    rw [← pow_add,initial_fee]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hp := Nat.two_pow_pos (7+118*scale n)
  rw [nodes,show 8+118*scale n = 7+118*scale n + 1 by omega,pow_succ]
  omega

end Data

end GI.Auxiliary.Normalization
