import GIReduce.Vector.Affine.Induced.Index
import GIReduce.Vector.Affine.Induced.Letters

/-!
# A direct packet when the final dimension is small

Only the final restricted dimension is used. The original frame
may be arbitrarily larger. The actual packet index is computed
by permutation sifting and the retained letter count is explicit.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Projected

variable {p d a k : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (C : N.Chain a (d+2))

theorem short_index :
    C.packed.packet.cover.index ≤ indexBound d a (d+2) C.last.child.dimension := by
  have hi := C.packed.index
  change Nat.card (⊤ : Subgroup C.last.child.G) ≤ _ at hi
  rw [Subgroup.card_top,← C.packed.packet.chosen.group.index_mul_card] at hi
  rw [LetterCover.index_eq]
  change (listGroup C.packed.packet.chosen.gens).index ≤ _
  rw [C.packed.packet.chosen.generated]
  have hh := C.last.child.action.slotDegree_le C.last.child.initial.group
  rw [← C.last.child.dimension_eq] at hh
  exact (le_of_mul_le_mul_right hi Nat.card_pos).trans
    (Nat.pow_le_pow_right (fee_pos _ _ _ _) (Nat.le_log_of_pow_le (by decide)
      (C.packed.charge.trans hh)))

theorem short_letters (h : C.last.child.dimension ≤ (d+2)^k) :
    C.packed.packet.cover.count ≤ 8*k*d := by
  refine C.packed.letters.trans (Nat.mul_le_mul_right _ ?_)
  refine (Nat.pow_le_pow_iff_right (by omega : 1 < d+2)).mp (C.packed.retain.trans ?_)
  have hx := C.last.child.action.slotDegree_le C.last.child.initial.group
  rw [← C.last.child.dimension_eq] at hx
  refine (Nat.pow_le_pow_left (hx.trans (Nat.pow_le_pow_left h 2)) 4).trans ?_
  rw [← pow_mul,← pow_mul,show k*(2*4) = 8*k by omega]

theorem short_slot (hd : 2 ≤ d) (h : C.last.child.dimension ≤ (d+2)^k) :
    C.packed.packet.cover.index ≤ (Scales.mk d).F ^ Price.indexPower a k ∧
      C.packed.packet.cover.count ≤ 8*k*d :=
  ⟨(short_index C).trans ((Price.index le_rfl hd h).trans
    (Nat.pow_le_pow_left (Scales.mk d).W_le_F _)),short_letters C h⟩

end GI.Vector.Affine.Frame.Projected
