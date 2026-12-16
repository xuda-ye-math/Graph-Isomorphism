import GITheory.Group.Classification.Bridge.ReeF4.Relation
import GITheory.Group.Classification.Bridge.ReeF4.Commute
import GITheory.Group.Classification.Bridge.Exceptional.Paired
import GITheory.Group.Classification.Bridge.Exceptional.Ree

/-!
# A rank-one subgroup in the large Ree fixed group

The terminal nodes of F₄ have different lengths and zero mutual pairing.
The exceptional twist exchanges them. Pair the copy of SL₂ at the long
endpoint with its Frobenius image at the short endpoint. Both orders of
this pair respect the defining relation, so the commuting product is fixed.
-/

namespace GI.Simple.ExceptionalBridge

open _root_.CFSG.Blueprint _root_.CFSG.Blueprint.Chevalley
open GeckBridge Matrix

theorem largeReeRoot : LargeReeRoot := by
  intro a K _ _ _ ha hK
  let : NeZero Tag.F4.rank := ⟨by decide⟩
  let e : Fin Tag.F4.rank → ℕ := fun i => if i ∈ reeF4Long then 2 ^ a else 2 ^ (a+1)
  have hq : 4 ≤ Nat.card K := by
    rw [hK]
    exact Nat.pow_le_pow_right (show 0 < 2 by decide) (show 2 ≤ 2*a+1 by omega)
  have hK' : Nat.card K = 2 ^ (a + (a+1)) := by rw [hK, two_mul, add_assoc]
  have h0 : e 0 = 2 ^ a := ite_eq_left (by decide)
  have h3 : e 3 = 2 ^ (a+1) := ite_eq_right (by decide)
  exact pairedRoot (A := adjointGroup .F4 K) (R := reeRelationGroup .F4 K reeF4Perm e)
    hq (rankOne .F4 K 0)
    ((rankOne .F4 K 3).comp (SpecialLinearGroup.map (iterateFrobenius K 2 a)))
    (rankOne_ne_one .F4 K 0)
    (fun u v => rankOne_commute (τ := .F4) 0 3 (by decide) (by decide)
      u (SpecialLinearGroup.map (iterateFrobenius K 2 a) v))
    (rankOne_mem .F4 K 0)
    (fun u => rankOne_mem .F4 K 3 (SpecialLinearGroup.map (iterateFrobenius K 2 a) u))
    (rankOne_relation K 2 a reeF4Perm e 0 3 (by decide) h0)
    (rankOne_relation_swap K 2 a (a+1) reeF4Perm e 0 3 (by decide) h3 hK')

end GI.Simple.ExceptionalBridge
