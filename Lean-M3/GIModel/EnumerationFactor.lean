import GIModel.FPT
import GIModel.Enumeration

/-!
# The degree coefficient is primitive recursive

A scan of the first n powers of two suffices to compute the ceiling
logarithm of n. After i comparisons its accumulator is the smaller of
i and the answer. This also covers n equal to zero or one.
-/

namespace GI

private def scanClog (n : ℕ) (q : ℕ × ℕ) : ℕ :=
  if 2 ^ q.1 < n then q.1.succ else q.2

private theorem scanClog_spec (n i : ℕ) :
    Nat.rec (motive := fun _ => ℕ) 0 (fun j v => scanClog n (j, v)) i =
      min i (Nat.clog 2 n) := by
  induction i with
  | zero => simp
  | succ i ih =>
    change scanClog n (i, Nat.rec (motive := fun _ => ℕ) 0
      (fun j v => scanClog n (j, v)) i) = _
    rw [ih]
    simp only [scanClog, ← Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]
    split <;> omega

theorem Enumeration.clog_primrec : Primrec (Nat.clog 2) := by
  have power : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
    Primrec₂.unpaired'.1 Nat.Primrec.pow
  have step : Primrec₂ scanClog :=
    (Primrec.ite
      (Primrec.nat_lt.comp (power.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd)) Primrec.fst)
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  apply (Primrec.nat_rec' Primrec.id (Primrec.const 0) step).of_eq
  intro n
  exact (scanClog_spec n n).trans (min_eq_right
    (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le))

/-- The exact normalized coefficient has no implicit numerical oracle. -/
theorem enumeration_factor (a : ℕ) :
    Primrec (fun d : ℕ => (2 : ℕ) ^ (a * (d * Nat.clog 2 (d + 2)))) ∧
      ∀ d : ℕ, 0 < (2 : ℕ) ^ (a * (d * Nat.clog 2 (d + 2))) := by
  have power : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
    Primrec₂.unpaired'.1 Nat.Primrec.pow
  have h := Enumeration.clog_primrec.comp
    (Primrec.nat_add.comp Primrec.id (Primrec.const 2))
  exact ⟨power.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const a)
    (Primrec.nat_mul.comp Primrec.id h)), fun _ => Nat.pow_pos (by decide)⟩

end GI
