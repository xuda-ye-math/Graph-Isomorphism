import GITheory.Group.Primitive.Order

/-!
# Independent checks of the primitive-order argument

The project convention uses right actions and invariant equivalence
relations. Mathlib uses left actions and blocks. The equivalence below
checks both directions for an arbitrary permutation subgroup without
reference to the position construction.
-/

namespace GI.PrimitiveAudit

open Equiv
open scoped Pointwise

variable {X : Type*} (H : Subgroup (Perm X))

theorem transport (r : Setoid X) (hr : (Primitive.action H).Invariant r)
    {x y : X} (h : r x y) (g : H) : r (g • x) (g • y) := by
  have h' := hr h g⁻¹
  change r ((g.val⁻¹)⁻¹ x) ((g.val⁻¹)⁻¹ y) at h'
  rw [inv_inv] at h'
  exact h'

theorem class_block (r : Setoid X) (hr : (Primitive.action H).Invariant r) (x : X) :
    MulAction.IsBlock H {y | r x y} := by
  apply MulAction.isBlock_iff_smul_eq_of_mem.mpr
  intro g a ha hga
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  change r x (g⁻¹ • y) ↔ r x y
  constructor
  · intro hy
    have ht := transport H r hr (r.iseqv.trans (r.iseqv.symm ha) hy) g
    rw [smul_inv_smul] at ht
    exact r.iseqv.trans hga ht
  · intro hy
    have ht := transport H r hr (r.iseqv.trans (r.iseqv.symm hga) hy) g⁻¹
    rw [inv_smul_smul] at ht
    exact r.iseqv.trans ha ht

theorem primitive_iff [Nontrivial X] :
    (Primitive.action H).Primitive ↔ MulAction.IsPreprimitive H X := by
  constructor
  · intro hp
    have : MulAction.IsPretransitive H X := ⟨Primitive.move_point hp⟩
    constructor
    intro B hb
    by_cases hs : B.Subsingleton
    · exact Or.inl hs
    obtain ⟨x,hx,y,hy,hne⟩ := Set.not_subsingleton_iff.mp hs
    let r : Setoid X := {
      r := fun a b => ∀ g : H, g • a ∈ B ↔ g • b ∈ B
      iseqv := ⟨fun _ _ => Iff.rfl, fun h g => (h g).symm, fun h k g => (h g).trans (k g)⟩ }
    have hi : (Primitive.action H).Invariant r := by
      intro a b he k g
      exact he (g*k⁻¹)
    have hr : r x y := by
      intro g
      constructor
      · intro h
        rw [← hb.smul_eq_of_mem hx h]
        exact Set.mem_smul_set.mpr ⟨y,hy,rfl⟩
      · intro h
        rw [← hb.smul_eq_of_mem hy h]
        exact Set.mem_smul_set.mpr ⟨x,hx,rfl⟩
    rcases hp.partitions r hi with he | he
    · rw [he] at hr; exact False.elim (hne hr)
    · right
      exact Set.eq_univ_of_forall (fun z => (Setoid.eq_top_iff.mp he x z 1).mp hx)
  · intro hp
    refine ⟨?_,inferInstance,?_⟩
    · intro x y
      obtain ⟨g,hg⟩ := MulAction.exists_smul_eq H x y
      refine ⟨g⁻¹,?_⟩
      change (g.val⁻¹)⁻¹ x = y
      rw [inv_inv]
      exact hg
    · intro r hr
      by_cases he : ∀ a b, r a b → a = b
      · exact Or.inl (Setoid.ext (fun a b => ⟨he a b, fun h => h ▸ r.iseqv.refl a⟩))
      push Not at he
      obtain ⟨a,b,hab,hne⟩ := he
      have hb := MulAction.IsPreprimitive.isTrivialBlock_of_isBlock (class_block H r hr a)
      rcases hb with hs | hu
      · exact False.elim (hne (hs (r.iseqv.refl a) hab))
      · have hall (x : X) : r a x := Set.eq_univ_iff_forall.mp hu x
        exact Or.inr (Setoid.eq_top_iff.mpr fun x y => r.iseqv.trans (r.iseqv.symm (hall x)) (hall y))

variable [Fintype X] [DecidableEq X]

theorem arbitrary_subgroup [Nontrivial X] (hp : MulAction.IsPreprimitive H X)
    (ha : ¬ alternatingGroup X ≤ H) : Nat.card H ≤ 2^(97 * Fintype.card X) :=
  Primitive.order ((primitive_iff H).mpr hp) ha

/-- For arbitrary action kernels the bound applies to the image. -/
theorem image_bound {G : Type*} [Group G] (ρ : RightAction G X) (hp : ρ.Primitive)
    (ha : ¬ alternatingGroup X ≤ ρ.toPerm.range) :
    Nat.card ρ.toPerm.range ≤ 2^(100 * Nat.card X) :=
  (ρ.primitive_order hp ha).trans (Nat.pow_le_pow_right (by decide) (by omega))

end GI.PrimitiveAudit

#print axioms GI.PrimitiveAudit.primitive_iff
#print axioms GI.PrimitiveAudit.arbitrary_subgroup
#print axioms GI.PrimitiveAudit.image_bound
