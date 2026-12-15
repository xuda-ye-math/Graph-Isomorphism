import GITheory.Group.Classification.Root

/-!
# Numerical estimates from exceptional order formulas

The input polynomials use the universal-group convention of
[NumberDB, table T258](https://numberdb.org/Orders_of_finite_groups_of_Lie_type_as_polynomials_in_q).
The estimates also apply to quotients. No order formula for a given
group is assumed as a theorem. In the twisted cases the positive
terms are paired with negative terms before estimating.
-/

namespace GI.Simple

inductive ExceptionalType
  | g2 | f4 | e6 | e7 | e8 | twistedE6 | triality | suzuki | smallRee | largeRee
  deriving DecidableEq

namespace ExceptionalType

/-- An upper bound on the order before dividing by the center. -/
def polynomial (q : ℕ) : ExceptionalType → ℕ
  | g2 => q^6 * (q^2-1) * (q^6-1)
  | f4 => q^24 * (q^2-1) * (q^6-1) * (q^8-1) * (q^12-1)
  | e6 => q^36 * (q^2-1) * (q^5-1) * (q^6-1) * (q^8-1) * (q^9-1) * (q^12-1)
  | e7 => q^63 * (q^2-1) * (q^6-1) * (q^8-1) * (q^10-1) * (q^12-1) * (q^14-1) * (q^18-1)
  | e8 => q^120 * (q^2-1) * (q^8-1) * (q^12-1) * (q^14-1) * (q^18-1) *
      (q^20-1) * (q^24-1) * (q^30-1)
  | twistedE6 => q^36 * ((q^2-1)*(q^5+1)) * ((q^6-1)*(q^9+1)) * (q^8-1) * (q^12-1)
  | triality => q^12 * ((q^2-1)*(q^8+q^4+1)) * (q^6-1)
  | suzuki => q^2 * ((q-1)*(q^2+1))
  | smallRee => q^3 * ((q-1)*(q^3+1))
  | largeRee => q^12 * ((q-1)*(q^3+1)) * ((q^4-1)*(q^6+1))

def exponent : ExceptionalType → ℕ
  | g2 => 14
  | f4 => 52
  | e6 => 78
  | e7 => 133
  | e8 => 248
  | twistedE6 => 78
  | triality => 28
  | suzuki => 5
  | smallRee => 7
  | largeRee => 26

theorem exponent_le (t : ExceptionalType) : t.exponent ≤ 248 := by cases t <;> decide

private theorem pair {q : ℕ} (hq : 0 < q) (a b : ℕ) (h : a ≤ b) :
    (q^a-1) * (q^b+1) ≤ q^(a+b) := by
  rw [pow_add,Nat.mul_add,Nat.mul_one,Nat.sub_mul,one_mul]
  have ht := Nat.pow_le_pow_right hq h
  have hl : q^b ≤ q^a * q^b := Nat.le_mul_of_pos_left _ (pow_pos hq _)
  omega

private theorem single {q : ℕ} (hq : 0 < q) (b : ℕ) (h : 1 ≤ b) :
    (q-1) * (q^b+1) ≤ q^(1+b) := by simpa only [pow_one] using pair hq 1 b h

private theorem triple {q : ℕ} (hq : 0 < q) :
    (q^2-1) * (q^8+q^4+1) ≤ q^10 := by
  rw [Nat.sub_mul,one_mul,Nat.mul_add,Nat.mul_add,mul_one,← pow_add,← pow_add]
  have h₁ : q^6 ≤ q^8 := Nat.pow_le_pow_right hq (by decide)
  have h₂ : q^2 ≤ q^4 := Nat.pow_le_pow_right hq (by decide)
  change q^10 + q^6 + q^2 - (q^8+q^4+1) ≤ _
  rw [Nat.sub_le_iff_le_add]
  omega

private theorem step {q n a : ℕ} (h : n ≤ q^a) (b : ℕ) :
    n * (q^b-1) ≤ q^(a+b) := by
  rw [pow_add]
  exact Nat.mul_le_mul h (Nat.sub_le _ _)

private theorem combine {q n m a b : ℕ} (h : n ≤ q^a) (h' : m ≤ q^b) :
    n*m ≤ q^(a+b) := by rw [pow_add]; exact Nat.mul_le_mul h h'

theorem bound (t : ExceptionalType) {q : ℕ} (hq : 0 < q) :
    t.polynomial q ≤ q^t.exponent := by
  have base (a : ℕ) : q^a ≤ q^a := le_rfl
  cases t with
  | g2 => exact step (step (base 6) 2) 6
  | f4 => exact step (step (step (step (base 24) 2) 6) 8) 12
  | e6 => exact step (step (step (step (step (step (base 36) 2) 5) 6) 8) 9) 12
  | e7 => exact step (step (step (step (step (step (step (base 63) 2) 6) 8) 10) 12) 14) 18
  | e8 =>
    exact step (step (step (step (step (step (step (step (base 120) 2) 8) 12) 14) 18) 20) 24) 30
  | twistedE6 =>
    have h := combine (combine (base 36) (pair hq 2 5 (by decide))) (pair hq 6 9 (by decide))
    exact step (step h 8) 12
  | triality => exact step (combine (base 12) (triple hq)) 6
  | suzuki => exact combine (base 2) (single hq 2 (by decide))
  | smallRee => exact combine (base 3) (single hq 3 (by decide))
  | largeRee =>
    exact combine (combine (base 12) (single hq 3 (by decide))) (pair hq 4 6 (by decide))

theorem uniform (t : ExceptionalType) {q : ℕ} (hq : 0 < q) : t.polynomial q ≤ q^248 :=
  (t.bound hq).trans (Nat.pow_le_pow_right hq t.exponent_le)

end ExceptionalType
end GI.Simple
