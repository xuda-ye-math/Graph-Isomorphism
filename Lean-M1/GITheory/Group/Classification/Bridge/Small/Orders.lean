import GITheory.Group.Classification.Bridge.Small.Elementary

/-!
# Arithmetic for the twenty-six sporadic orders

The rows follow the case order of the pinned
[carrier function](https://github.com/AxiomMath/CFSG/blob/b74053fde8c09f763d5537cedc5270ef8a8676b0/CFSG/Blueprint/NativeSporadic.lean#L152-L178).
The source theorem for each row is recorded in
`Verification/logs/small-bridge.md`. The table contains numbers only.
Using it for a particular carrier requires evidence about that carrier's
cardinality.
-/

namespace GI.Simple.SmallBridge

def orders : List ℕ :=
  [
   7920, -- M11
   95040, -- M12
   443520, -- M22
   10200960, -- M23
   244823040, -- M24
   175560, -- J1
   604800, -- J2
   50232960, -- J3
   86775571046077562880, -- J4
   4157776806543360000, -- Co1
   42305421312000, -- Co2
   495766656000, -- Co3
   64561751654400, -- Fi22
   4089470473293004800, -- Fi23
   1255205709190661721292800, -- Fi24Prime
   44352000, -- HS
   898128000, -- McL
   4030387200, -- He
   145926144000, -- Ru
   448345497600, -- Suz
   460815505920, -- ONan
   273030912000000, -- HN
   51765179004000000, -- Ly
   90745943887872000, -- Th
   4154781481226426191177580544000000, -- B
   808017424794512875886459904961710757005754368000000000] -- M

theorem orders_length : orders.length = 26 := by decide

theorem orders_distinct : orders.Nodup := by decide

theorem baby_value : 2^41 * 3^13 * 5^6 * 7^2 * 11 * 13 * 17 * 19 * 23 * 31 * 47 =
    4154781481226426191177580544000000 := by decide

theorem monster_value :
    2^46 * 3^20 * 5^9 * 7^6 * 11^2 * 13^3 * 17 * 19 * 23 * 29 * 31 * 41 * 47 * 59 * 71 =
    808017424794512875886459904961710757005754368000000000 := by decide

theorem order_lt {n : ℕ} (hn : n ∈ orders) : n < 2^180 := by
  have h : orders.all (fun k => decide (k < 2^180)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp h) n hn)

theorem order_le {n : ℕ} (hn : n ∈ orders) : n ≤ 2^248 :=
  (order_lt hn).le.trans (Nat.pow_le_pow_right (by decide) (by decide))

theorem sporadic {T H : Type*} [Group T] [Group H] (e : T ≃* H)
    (hh : Nat.card H ∈ orders) : Nat.card T ≤ 2^248 := by
  rw [Nat.card_congr e.toEquiv]
  exact order_le hh

theorem of_sporadic {T H : Type*} [Group T] [Group H] (e : T ≃* H)
    (hh : Nat.card H ∈ orders) : ExceptionalModel T :=
  Or.inl (sporadic e hh)

end GI.Simple.SmallBridge
