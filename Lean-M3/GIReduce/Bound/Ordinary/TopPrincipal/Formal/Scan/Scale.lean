import GIReduce.Bound.Ordinary.Elementary.AdaptiveScale

/-!
# Adaptive degree times binary logarithm

Write the graph base as two to the power d times the ceiling of
log₂(d+2). The square-root floor on the internal degree costs at most
the fourth power of the module dimension. The fixed padding changes
only the absolute exponent of the graph base.
-/

namespace GI.Faithful.Ordinary.Elementary.Completion.Ticket

def scanBase (d : ℕ) := 2 ^ (d * Nat.clog 2 (d+2))

noncomputable def scanFactor := 1 + Scales.vectorPadSeed.d * Scales.vectorPadSeed.r

theorem scanBase_pos (d : ℕ) : 0 < scanBase d := Nat.pow_pos (by decide)

theorem scanBase_mono : Monotone scanBase := by
  intro d e h
  exact Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul h (Nat.clog_mono_right 2 (Nat.add_le_add_right h 2)))

theorem F_le_scanBase {d : ℕ} (hd : 5 ≤ d) : (Scales.mk d).F ≤ scanBase d := by
  have h : Nat.log 2 (d+4) < d+1 := by
    apply Nat.log_lt_of_lt_pow (by omega)
    rw [Nat.pow_succ]
    have := Binary.succ_le_pow d
    omega
  have he : Nat.log 2 (1 + Nat.log 2 (d+4)) < Nat.clog 2 (d+2) :=
    Nat.log_lt_of_lt_pow (by omega) ((by omega : 1 + Nat.log 2 (d+4) < d+2).trans_le
      (Nat.le_pow_clog (by decide) _))
  have hr : loglogUp d ≤ Nat.clog 2 (d+2) := by unfold loglogUp; omega
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left _ hr)

private theorem square_root_log (n : ℕ) (hn : 0 < n) :
    (n.sqrt+1) * Nat.clog 2 (n.sqrt+1+2) ≤ 4*n := by
  have hs : 0 < n.sqrt := Nat.sqrt_pos.mpr hn
  have h : Nat.clog 2 (n.sqrt+1+2) ≤ n.sqrt+1 := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.pow_succ]
    have := Binary.succ_le_pow n.sqrt
    omega
  refine (Nat.mul_le_mul_left _ h).trans ?_
  nlinarith [Nat.sqrt_le n,Nat.sqrt_le_self n]

private theorem padded_log (s : Scales) (hd : 5 ≤ s.d) :
    s.vectorPad.d * s.vectorPad.r ≤ (s.d * s.r) * scanFactor := by
  rcases s.vectorPad_cases with h|h
  · rw [h]
    exact Nat.le_mul_of_pos_right _ (Nat.add_pos_left (by decide) _)
  rw [h]
  exact (Nat.le_add_left _ 1).trans (Nat.le_mul_of_pos_left _
    (Nat.mul_pos ((by decide : 0 < 5).trans_le hd) s.r_pos))

theorem adaptive_scan_log {d m : ℕ} (hd : 5 ≤ d) :
    (adaptive d m).d * (adaptive d m).r ≤
      (d * Nat.clog 2 (d+2)) * scanFactor + 4 * Nat.log 2 m := by
  let s := Scales.mk d
  rcases le_total ((Nat.log 2 m).sqrt+1) s.vectorPad.d with h|h
  · have he : adaptive d m = s.vectorPad := by rw [adaptive,max_eq_left h]
    rw [he]
    exact (padded_log s hd).trans (Nat.le_add_right _ _)
  have hp : 0 < Nat.log 2 m := by
    by_contra! h₀
    rw [Nat.eq_zero_of_le_zero h₀,Nat.sqrt_zero] at h
    exact (by decide : ¬5 ≤ 0+1) (hd.trans (s.vectorPad_ge.trans h))
  have he : (adaptive d m).d = (Nat.log 2 m).sqrt+1 := max_eq_right h
  rw [Scales.r,he]
  exact (square_root_log _ hp).trans (Nat.le_add_left _ _)

theorem adaptive_scan {d m n : ℕ} (hd : 5 ≤ d) (hm : 0 < m) (hs : m ≤ n^2) :
    2 ^ ((adaptive d m).d * (adaptive d m).r) ≤ scanBase d ^ scanFactor * n^8 := by
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) (adaptive_scan_log (m := m) hd)).trans ?_
  rw [Nat.pow_add,Nat.pow_mul,scanBase,Nat.mul_comm 4,Nat.pow_mul 2 (Nat.log 2 m),
    show (8 : ℕ) = 2 * 4 from rfl,Nat.pow_mul n]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((Nat.pow_log_le_self _ hm.ne').trans hs) _)

end GI.Faithful.Ordinary.Elementary.Completion.Ticket
