import GITheory.Group.Classification.Bridge.Exceptional.G2.RankOne
import GITheory.Group.Classification.Bridge.Exceptional.Paired
import GITheory.Group.Classification.Bridge.Exceptional.Ree
import GITheory.Group.Classification.Bridge.ReeF4.Relation

/-!
# A rank-one image in the small Ree fixed group

The relation exchanges the two Weyl words because their coefficients
belong to the prime field. Conjugating the original pairs of elementary
subgroups by the exchanged words gives pairs with commuting images.
The product of each pair then belongs to the diagonal of the relation.
-/

namespace GI.Simple.ExceptionalBridge

open _root_.CFSG.Blueprint _root_.CFSG.Blueprint.Chevalley
open GeckBridge G2 Matrix

private theorem conjugate_pair {M : Type} [Group M] {R : Subgroup (M × M)}
    {a b x y : M} (h : (a, b) ∈ R) (k : (x, y) ∈ R) :
    (a * x * a⁻¹, b * y * b⁻¹) ∈ R :=
  R.mul_mem (R.mul_mem h k) (R.inv_mem h)

theorem smallReeRoot : SmallReeRoot := by
  intro a K _ _ _ ha hK
  let : NeZero Tag.G2.rank := ⟨by decide⟩
  let e : Fin Tag.G2.rank → ℕ := fun i => if i ∈ reeG2Long then 3 ^ a else 3 ^ (a+1)
  let R := reeRelationGroup .G2 K reeG2Perm e
  have hq : 4 ≤ Nat.card K := by
    rw [hK]
    exact le_trans (show 4 ≤ 3 ^ 2 by decide)
      (Nat.pow_le_pow_right (show 0 < 3 by decide) (show 2 ≤ 2*a+1 by omega))
  have hK' : Nat.card K = 3 ^ (a + (a+1)) := by rw [hK, two_mul, add_assoc]
  have h0 : e 0 = 3 ^ a := ite_eq_left (by decide)
  have h1 : e 1 = 3 ^ (a+1) := ite_eq_right (by decide)
  have hw : (rankOne .G2 K 0 (word K), rankOne .G2 K 1 (word K)) ∈ R := by
    have h := rankOne_relation K 3 a reeG2Perm e 0 1 (by decide) h0 (word K)
    rw [MonoidHom.comp_apply, word_fixed] at h
    exact h
  have hw' : (rankOne .G2 K 1 (word K), rankOne .G2 K 0 (word K)) ∈ R := by
    have h := rankOne_relation K 3 (a+1) reeG2Perm e 1 0 (by decide) h1 (word K)
    rw [MonoidHom.comp_apply, word_fixed] at h
    exact h
  refine pairedRoot (A := adjointGroup .G2 K) (R := R) hq
    (reflectedRank K 1 0)
    ((reflectedRank K 0 1).comp (SpecialLinearGroup.map (iterateFrobenius K 3 a)))
    (reflectedRank_ne_one K 1 0)
    (fun u v => (reflectedRank_commute K (SpecialLinearGroup.map (iterateFrobenius K 3 a) v) u).symm)
    (reflectedRank_mem K 1 0)
    (fun u => reflectedRank_mem K 0 1 (SpecialLinearGroup.map (iterateFrobenius K 3 a) u)) ?_ ?_
  · intro u
    have h := rankOne_relation K 3 a reeG2Perm e 0 1 (by decide) h0 u
    rw [MonoidHom.comp_apply, reflectedRank_apply, reflectedRank_apply]
    exact conjugate_pair hw' h
  intro u
  have h := rankOne_relation_swap K 3 a (a+1) reeG2Perm e 0 1 (by decide) h1 hK' u
  rw [MonoidHom.comp_apply, reflectedRank_apply, reflectedRank_apply]
  exact conjugate_pair hw h

end GI.Simple.ExceptionalBridge
