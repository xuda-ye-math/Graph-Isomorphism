import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import GITheory.Abelian.Realize.Permutation
import GITheory.Group.Height.Proper.Power
import GITheory.Group.Height.Outer.Order.Exceptional
import GITheory.Group.Semisimple.Orders

/-!
# Comparing the automorphism and linear costs of one position

For dimension m, use the smaller of the order of GL(m,p) and
the order of the automorphism group. When the dimension is large,
either the elementary logarithmic generating set or the classified
constant power estimate suffices. Below both thresholds the field
length times the dimension is small. This comparison avoids any
additional generation hypothesis on the simple factor.
-/

namespace GI.Abelian.Realize

open GI.Bound.CurrentTop GI.Simple

variable {d m p : ℕ}

private theorem eta_predecessor (hd : 5 ≤ d) : d - 1 ≤ eta d := by
  have h := Nat.factorial_mul_pow_le_factorial (m := 1) (n := d-1)
  rw [Nat.factorial_one,one_mul,show 1 + (d-1) = d by omega] at h
  exact (Nat.le_log_of_pow_le (by decide : 1 < 2) h).trans
    ((Nat.log_le_clog _ _).trans (le_max_right _ _))

private theorem growth {u : ℕ} (hu : 64 < u) : 320 * u ≤ 2^(u-1) := by
  induction u,hu using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.succ_sub_one,show 2^k = 2^(k-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    omega

private theorem field_bound (hd : 5 ≤ d) (hp : p ≤ d)
    (hm : 8*m < min 20282 (eta d)) : Nat.clog 2 p * m ≤ 8 * eta d := by
  by_cases hs : Nat.clog 2 p ≤ 64
  · exact (Nat.mul_le_mul_right m hs).trans (by omega)
  have hl := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp
    (show Nat.clog 2 p - 1 < Nat.clog 2 p by omega)
  have hg := growth (not_le.mp hs)
  have he := eta_predecessor hd
  exact (Nat.mul_le_mul_left (Nat.clog 2 p) (show m ≤ 2560 by omega)).trans (by omega)

variable {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]

private theorem automorphism_power (models : GI.CFSG.Factors) {k : ℕ} (hk : 20282 ≤ k) :
    Nat.card (MulAut T) ≤ Nat.card T ^ k := by
  by_cases ha : NaturalAlternating T
  · have ht : 2 ≤ Nat.card T := Finite.one_lt_card
    have he := Subgroup.card_eq_card_quotient_mul_card_subgroup (Simple.inner T)
    rw [← Nat.card_congr
      (show T ≃* Simple.inner T from MonoidHom.ofInjective conj_injective).toEquiv] at he
    change Nat.card (MulAut T) = Nat.card (Outer T) * Nat.card T at he
    rw [he,ha.outer_card]
    apply (Nat.mul_le_mul_right _ ht).trans
    rw [← pow_two]
    exact Nat.pow_le_pow_right (Nat.card_pos (α := T)) ((by decide : 2 ≤ 20282).trans hk)
  have extend {a b : ℕ} (h : Nat.card (MulAut T) ≤ Nat.card T ^ a) (hle : a ≤ b) :
      Nat.card (MulAut T) ≤ Nat.card T ^ b := h.trans (Nat.pow_le_pow_right Nat.card_pos hle)
  exact extend (models.aut_power ha) hk

theorem coordinate_order (models : GI.CFSG.Factors) (hd : 5 ≤ d)
    (hp : p ≤ d) (hm : 0 < m) (ht : EmbedsSym d T) :
    ∃ b : ℕ, 14 * eta d + b ≤ 16 * eta d * m ∧
      (Nat.card (MulAut T) ≤ 2^b ∨ p^(m^2) ≤ 2^b) := by
  by_cases hh : m = 1
  · subst m
    refine ⟨eta d,by omega,Or.inr ?_⟩
    rw [one_pow,pow_one]
    exact (hp.trans (Nat.self_le_factorial _)).trans ((Nat.le_pow_clog (by decide) _).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))
  refine ⟨8 * eta d * m,?_,?_⟩
  · have he := Nat.mul_le_mul_left (eta d) (show 2 ≤ m by omega)
    rw [Nat.mul_assoc,Nat.mul_assoc 16]
    omega
  by_cases h : 8*m < min 20282 (eta d)
  · right
    have he := Nat.mul_le_mul_right m (field_bound hd hp h)
    rw [Nat.mul_assoc,← pow_two] at he
    exact (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) p) _).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) he)
  left
  have ho := section_order ht
  have he := Nat.mul_le_mul_left (eta d) (not_lt.mp h)
  rw [← Nat.mul_assoc,Nat.mul_comm (eta d) 8] at he
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) he)
  rcases le_total 20282 (eta d) with h'|h'
  · rw [min_eq_left h',pow_mul]
    have hx (k : ℕ) (hk : 20282 ≤ k) : Nat.card (MulAut T) ≤ (2 ^ eta d) ^ k :=
      (automorphism_power (T := T) models hk).trans (Nat.pow_le_pow_left ho k)
    exact hx _ le_rfl
  rw [min_eq_right h',← pow_two]
  exact aut_square ho

end GI.Abelian.Realize
