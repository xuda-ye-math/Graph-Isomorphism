import GITheory.Table.Block.Solvable
import GIReduce.Table.Primitive.Payload

/-!
# Base-size filters for the primitive search

A short base means the point-image list fits the packet side of the
cap. A base with at most b + 1 entries also suffices when the first b
images fit the parameter side and the last fits the packet side.
There is no need to find the base to obtain this guarantee.
-/

namespace GI.Tables

open GI.Faithful GI.Bound

variable {G : Type} [Group G] {d s k n m b c : ℕ} (R : Numbered d s G)
    (t : Tables.Input G)

theorem window_of_degree (hn : n ≤ (d + 2) ^ c) (hk : c ^ 2 ≤ k + 1) :
    Nat.clog 2 n * Nat.log 2 n ≤ (Scales.mk d).r ^ 2 * (k + 1) := by
  have h : Nat.clog 2 n ≤ (Scales.mk d).r * c := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.pow_mul]
    exact le_trans hn (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _)
  exact le_trans (Nat.mul_le_mul h ((Nat.log_le_clog _ _).trans h))
    (by rw [← Nat.pow_two, Nat.mul_pow]; exact Nat.mul_le_mul_left _ hk)

theorem power_le_limit (ht : n ≤ t.rows)
    (h : Nat.clog 2 n * b ≤ (Scales.mk d).r ^ 2 * (k + 1)) :
    n ^ (b + 1) ≤ limit R t k := by
  have hn : n ≤ t.measure R := by have := t.header R; omega
  rw [Nat.pow_succ]
  apply Nat.mul_le_mul
  · apply le_trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) b)
    change _ ≤ (2 ^ ((Scales.mk d).r ^ 2)) ^ (k + 1)
    rw [← Nat.pow_mul, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) h
  · exact le_trans hn (Nat.le_self_pow (Nat.succ_ne_zero k) _)

theorem small_base_le_limit (ht : n ≤ t.rows) (hb : b ≤ k + 1) : n ^ b ≤ limit R t k := by
  have hn := t.header R
  have h := Nat.pow_le_pow_left (show n ≤ t.measure R by omega) b
  apply le_trans (le_trans h (Nat.pow_le_pow_right (by omega) hb))
  exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (Scales.mk d).P_pos)

namespace Layer

variable {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (p : Layer ρ σ) (a : Fin m) (hn : n ≤ t.rows) (hp : (p.children a).action.Primitive)

include hn hp

theorem local_of_base (hx : Image.BaseSize (p.children a).action b) (hb : b ≤ k + 1) :
    p.LocalCase R t a k := by
  rw [local_iff]
  exact Or.inr (le_trans (Image.order_of_base _ (Image.positive _ hp) hx)
    (small_base_le_limit R t ((p.count_le a).trans hn) hb))

theorem local_of_window (hx : Image.BaseSize (p.children a).action (b + 1))
    (hb : Nat.clog 2 (p.children a).points.length * b ≤ (Scales.mk d).r ^ 2 * (k + 1)) :
    p.LocalCase R t a k := by
  rw [local_iff]
  exact Or.inr (le_trans (Image.order_of_base _ (Image.positive _ hp) hx)
    (power_le_limit R t ((p.count_le a).trans hn) hb))

end Layer

namespace Residual

variable {R t} (x : Residual R t k)

theorem no_small_base (hb : b ≤ k + 1) : ¬ Image.BaseSize (x.p.children x.a).action b :=
  fun hx => x.order.not_ge (le_trans (Image.order_of_base _ (Image.positive _ x.primitive) hx)
    (small_base_le_limit R t ((x.p.count_le x.a).trans x.rows) hb))

theorem center_bot : Subgroup.center (x.p.children x.a).action.toPerm.range = ⊥ := by
  by_contra h
  exact x.no_small_base (Nat.succ_le_succ (Nat.zero_le _)) (Image.base_of_center _ x.primitive h)

theorem above_window (hx : Image.BaseSize (x.p.children x.a).action (b + 1)) :
    (Scales.mk d).r ^ 2 * (k + 1) < Nat.clog 2 (x.p.children x.a).points.length * b := by
  by_contra! h
  exact x.order.not_ge (le_trans (Image.order_of_base _ (Image.positive _ x.primitive) hx)
    (power_le_limit R t ((x.p.count_le x.a).trans x.rows) h))

end Residual

end GI.Tables
