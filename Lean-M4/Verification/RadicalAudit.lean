import GIReduce.Table.Fixed.Estimates.Radical.Socle
import GIReduce.Table.Fixed.Estimates.Radical.Fourth

/-!
# Independent checks for the radical and mixed quotient action

Check the computed kernel against every normal subgroup. Verify the
ordinary affine numerical estimates with arbitrary presentations, and
both bounds on the same marked domain. A degree seven transposition
tests the need for orientation labels.
-/

namespace GI.Verification.RadicalAudit

open GI.Tables GI.Tables.Fixed GI.Tables.Label GI.Tables.Label.Decode

variable {d k a n : ℕ} (r : Rates) (hd : 5 ≤ d)
    (test : Simple.ExceptionalOrder.{0} d a) (x : ImageTask d k)

theorem computed :
    let z := Radical.Cost.run r hd test x
    (∀ K : Subgroup x.P, K.Normal → (Group.IsSolvable K ↔ K ≤ z.1.base.group)) ∧
      Function.Bijective z.1.minimal ∧
      z.2 ≤ (Radical.Cost.total r a).eval (Scales.mk d).P x.N := by
  intro z
  refine ⟨?_,z.1.enumerates,Radical.Cost.priced r hd test x⟩
  intro K hK
  exact ⟨fun _ => z.1.largest K,
    fun h => Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective h)⟩

theorem any_labels (z : Radical.Done x a) (τ : RightAction x.P (Fin n))
    (hb : z.base.group ≤ τ.toPerm.ker) (i : Fin n) :
    let w := z.marking hd τ hb i
    Function.Injective (z.quotientAction hd τ hb i) ∧
      (∀ g, (∀ j, w.points.act j g = j) ↔ g ∈ z.base.group) ∧
      (∀ g, (∀ j ∈ w.active, w.points.act j g = j) → τ.act i g = i) := by
  intro w
  exact ⟨z.faithful hd τ hb i,fun g => (w.points.ker_iff_fixed g).symm.trans
    (by rw [show w.points.toPerm.ker = z.base.group from z.kernel_eq hd τ hb i]),
    fun g hg => z.detect hd τ hb i ((w.points.mem_atPoints _ _).mpr hg)⟩

theorem affine (z : Radical.Done x a) (F : First x) (hf : IsMulCommutative F.U) :
    Nat.card z.base.group ≤ x.b ^ 14 ∧
      (z.columns.map Radical.Column.count).sum ≤ 13 * Nat.clog 2 x.b :=
  ⟨z.toState.small F hf,z.toState.width F hf⟩

theorem same_marking (z : Radical.Done x a) (F : First x) (hf : IsMulCommutative F.U)
    (τ : RightAction x.P (Fin n)) (hb : z.base.group ≤ τ.toPerm.ker) (i : Fin n)
    (hn : n ≤ x.N ^ 4) :
    let w := z.marking hd τ hb i
    Nonempty (Restriction τ i w.layer w.active d (Radical.localWidth n (Radical.fourth d a))) ∧
      allowance w.m (Radical.localWidth n (Radical.fourth d a)) ≤
        (Radical.fourthCap a).eval (2 ^ ((Scales.mk d).r ^ 4)) x.N ∧
      (Simple.ExceptionalAut.{0} d a →
        Nonempty (Restriction τ i w.layer w.active d (Radical.localWidth n (Radical.narrow d a))) ∧
        allowance w.m (Radical.localWidth n (Radical.narrow d a)) ≤
          (Radical.areaCap a).eval (Scales.mk d).P x.N) := by
  intro w
  exact ⟨⟨z.restriction hd τ hb i Radical.LocalCap.fourth_bound⟩,
    z.fourth_le hd τ hb i F hf le_rfl hn,fun h =>
      ⟨⟨z.restriction hd τ hb i (Radical.LocalCap.narrow_bound h)⟩,
        z.area_le hd τ hb i F hf le_rfl hn⟩⟩

namespace Orientation

local instance : IsSimpleGroup (Alt 7) :=
  alternatingGroup.isSimpleGroup (by rw [Nat.card_fin]; decide)

local instance : Group.IsPerfect (Alt 7) :=
  GI.Alternating.perfect (by rw [Nat.card_fin]; decide)

def odd : MulAut (Fin 1 → Alt 7) :=
  MulEquiv.arrowCongr (Equiv.refl _) (MulAut.conjNormal (Equiv.swap 0 1))

#guard Letters.signCode 1 == 0
#guard Letters.signCode (-1) == 1

theorem odd_detected :
    odd ∉ (Letters.signed (by decide : 7 ≤ 7) (MonoidHom.id (MulAut (Fin 1 → Alt 7)))).toPerm.ker := by
  intro h
  obtain ⟨y,hy⟩ := (Letters.even_iff _ _ _).mp h
  have he : MulAut.conjNormal (Equiv.swap (0 : Fin 7) 1) = MulAut.conj (y 0) := by
    apply MulEquiv.ext
    intro t
    exact congrFun (DFunLike.congr_fun hy (fun _ => t)) 0
  rw [← MulAut.conjNormal_val] at he
  have hh := congrArg (decode (by decide : 7 ≤ 7)) he
  rw [decode_conj,decode_conj] at hh
  have ht := Equiv.Perm.mem_alternatingGroup.mp (y 0).property
  rw [← hh,Equiv.Perm.sign_swap (by decide)] at ht
  exact (by decide : (-1 : ℤˣ) ≠ 1) ht

end Orientation

end GI.Verification.RadicalAudit

#print axioms GI.Verification.RadicalAudit.computed
#print axioms GI.Verification.RadicalAudit.any_labels
#print axioms GI.Verification.RadicalAudit.affine
#print axioms GI.Verification.RadicalAudit.same_marking
#print axioms GI.Verification.RadicalAudit.Orientation.odd_detected
#print axioms GI.Tables.Fixed.Joint.OrderLocator.ready
#print axioms GI.Tables.Fixed.Joint.OrderLocator.fourth_shape
