import GIReduce.Auxiliary.Normalization.Partition

/-!
# Inspecting a single cell

Only test primitivity indirectly. Once the sign has been imposed,
the order identifies a full alternating image. Any other image with
order exceeding the primitive bound must split into orbits or blocks.
-/

namespace GI.Auxiliary.Normalization

open Equiv

variable {G X : Type} [Group G] [DecidableEq X] {π : G →* Perm X} {s : ℕ}

namespace Path

variable (x : Path π s) (D : Data π) (u : Focus x.frame)

theorem full_iff (hsize : threshold s ≤ u.cell.size) (hs : u.cell.pending = false) :
    2*x.imageSize D u = u.cell.size.factorial ↔
      alternatingGroup u.cell.points ≤ u.action.range := by
  let : Nontrivial ↥u.cell.points := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_coe]
    exact lt_of_lt_of_le (by decide : 1 < 8) ((eight s).trans hsize))
  have hle : u.action.range ≤ alternatingGroup u.cell.points := u.valid.even hs
  have he := two_mul_nat_card_alternatingGroup (α := ↥u.cell.points)
  rw [Nat.card_perm,Nat.card_eq_fintype_card (α := ↥u.cell.points),Fintype.card_coe] at he
  rw [imageSize_eq,Cell.size,← he]
  refine ⟨fun h => (Subgroup.eq_of_le_of_card_ge hle ?_).ge,fun h => ?_⟩
  · exact Nat.le_of_mul_le_mul_left h.ge (by decide)
  · rw [le_antisymm hle h]

def inspect : Witness x.frame ⊕ PLift (x.frame.Ready u.cell (u.perm.mem_iff.mpr List.mem_cons_self)) :=
  if h : u.cell.size < threshold s then .inl (u.discardSmall h)
  else if t : u.cell.pending = true then .inl (u.takeSign t)
  else
    have ht : u.cell.pending = false := Bool.eq_false_iff.mpr t
    if e : 2*x.imageSize D u = u.cell.size.factorial then
      .inr ⟨le_of_not_gt h,ht,(x.full_iff D u (le_of_not_gt h) ht).mp e⟩
    else if k : x.imageSize D u ≤ 2^(97*u.cell.size) then
      let b := u.discard (by
        rw [← x.imageSize_eq D]
        exact k.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))
      .inl (b.kernel u.action rfl)
    else if o : x.orbit D u = u.cell.points then
      have np : ¬ (RightAction.ofPerm u.action).Primitive := by
        intro hp
        have hn := mt (x.full_iff D u (le_of_not_gt h) ht).mpr e
        have hm := RightAction.primitive_order (RightAction.ofPerm u.action) hp (by simpa using hn)
        rw [RightAction.toPerm_ofPerm,Nat.card_eq_fintype_card (α := ↥u.cell.points),
          Fintype.card_coe,← x.imageSize_eq D] at hm
        exact k hm
      .inl (x.imprimitive D u (le_of_not_gt h) (x.transitive D u o) np)
    else .inl (x.intransitive D u o)

end Path

end GI.Auxiliary.Normalization
