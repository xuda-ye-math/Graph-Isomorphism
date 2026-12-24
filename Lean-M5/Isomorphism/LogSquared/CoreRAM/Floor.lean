import GIReduce.Bound.LogSquared.CoreSearch.Install

/-!
# The decision charge always contains one full service allowance

Every search begins with the denominator. Its radical term occurs
even if the first test splits or the vector cover has degree zero.
This lower bound lets the block use its padded loop instead of
matching a shorter semantic trace instruction by instruction.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.CoreSearch
open GI.Vector.Homogeneous
variable {d p u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

theorem compute_floor (d m fee : ℕ) : fee ≤ computeCost d m fee :=
  (show fee ≤ roundCost d m fee from Nat.le_add_right _ _).trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _)))

theorem kernel_floor (N : GI.Vector.Affine.Frame.{0,0} p P d) (fee : ℕ) :
    fee ≤ kernelUnits N fee := by
  unfold kernelUnits
  exact Nat.le_add_right_of_le (Nat.le_add_left_of_le
    ((compute_floor _ _ _).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))))

theorem choice_floor (A : Relative N u w v) (fee : ℕ) : fee ≤ (choose A fee).2 := by
  have h : fee ≤ denominator A fee :=
    Nat.le_add_left_of_le (Nat.le_add_right_of_le (kernel_floor _ _))
  exact Nat.le_add_right_of_le h

end GI.LogSquared.Wide.CoreSearch
end
