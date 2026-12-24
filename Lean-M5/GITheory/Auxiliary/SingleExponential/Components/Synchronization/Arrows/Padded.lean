import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Price

/-!
# One allowance for the paired leaves and all field branches

The charge uses the original leaf count before a move to pairs and
the incoming allowance before the large-level comparison. In particular
the final factor is paid once. The last two inequalities use the actual
integer batch parameter of the retained ordinary requests.
-/

set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization

theorem padded_level {s A B b w m d c : ℕ} (hs : 1 ≤ s)
    (paid : A * w ^ 2 ≤ 2 ^ (3 * s + 1) * m ^ 2) (square : B ≤ A ^ 2)
    (level : b ^ 7 ≤ B ^ 8)
    (dim : d ≤ 2 ^ (18990 * s + 9) * w)
    (big : 2 ^ (121607 * s) ≤ b) (hc : 32 ≤ c) :
    2 ^ (2 * s) * (b * b) ≤ b ^ 3 ∧ b * d ^ 16 ≤ m ^ 16 ∧
    let t := eighthRoot b
    2 ≤ t ∧ 2 ^ (2 * s) * (b * b) ≤ t ^ c ∧ t * d ^ 2 ≤ m ^ 2 := by
  have h : 2 ^ (2 * s) ≤ b :=
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right s (by decide : 2 ≤ 121607))).trans big
  have small := batch_large_level_budget hs paid square level dim big
  refine ⟨?_, small, two_le_eighthRoot (large_level_rows hs big),
    large_level_field_count hs big hc, eighthRoot_small small⟩
  exact (Nat.mul_le_mul_right (b * b) h).trans_eq (by ring)

end GI.Auxiliary.SingleExponential.Components.Synchronization
