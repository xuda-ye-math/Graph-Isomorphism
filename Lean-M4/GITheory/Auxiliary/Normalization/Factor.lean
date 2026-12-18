import GITheory.Auxiliary.Normalization.Product

/-!
# A single alternating factor has single-exponential order

The original threshold and the ceiling in the width are both needed
here. A normalized product with no factors incurs no such cost.
-/

namespace GI.Auxiliary.Normalization

open Equiv

variable {G X : Type*} [Group G] [DecidableEq X]
  {π : G →* Perm X} {s : ℕ} {K L : Subgroup G}

theorem width_charge (s : ℕ) (h : threshold s ≤ s) :
    threshold s * width s ≤ 2*s := by
  unfold width
  exact (Nat.mul_div_le _ _).trans (by omega)

namespace Frame.Normal

variable {f : Frame π s} (h : f.Normal) (i : f.Labels)

theorem size_le : i.val.size ≤ s :=
  le_trans (Finset.single_le_sum (f := fun j : f.Labels => j.val.size)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) f.total_size

include h in
theorem factor_order : Nat.card (f.Factor i) ≤ 2^(2*s) := by
  have ha := size_le i
  have hr := (h.ready _ (f.listed i)).1.trans ha
  have hk := Nat.mul_le_mul_left (threshold s) (f.valid _ (f.listed i)).cap
  have hi := Nat.card_le_card_of_injective _ (alternatingGroup i.val.points).subtype_injective
  rw [Nat.card_perm, Nat.card_eq_fintype_card (α := ↥i.val.points), Fintype.card_coe] at hi
  exact hi.trans ((block_bound ha).trans (Nat.pow_le_pow_right (by decide)
    (hk.trans (width_charge s hr))))

end Frame.Normal

end GI.Auxiliary.Normalization
