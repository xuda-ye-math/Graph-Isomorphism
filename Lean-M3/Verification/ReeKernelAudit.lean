import GITheory.Group.Height.Outer.Ree.Kernel.Bound
import GITheory.Group.Height.Outer.Opposite.Weyl

/-!
# Checks for the small Ree upper subgroup

The coordinate tests read both directions of the cube and first
coordinate relation. The derived bound is also applied to arbitrary
groups of automorphisms stabilizing the two subgroups and to the
separate Weyl generator argument.
-/

namespace GI.Verification.ReeKernelAudit

open GI.Ree GI.Height.OuterBudget.SmallRee GI.Height.OuterBudget.Opposite

variable {F : Type*} [Field F] [CharP F 3] {π : F ≃+* F}

theorem fibers (hπ : Twist π) (x y z b c d : F) :
    (shift π x y z ^ 3 = shift π b c d ^ 3 ↔ x = b) ∧
    (∀ w : F, ∃ g ∈ U hπ, g ^ 3 = shift π 0 0 w) := by
  refine ⟨?_,fun w => (cubes hπ _).mp (shift_mem_Z π w)⟩
  rw [shift_cube hπ,shift_cube hπ]
  exact ⟨fun h => first_injective hπ (neg_injective (shift_injective π h).2.2),
    fun h => by rw [h]⟩

theorem two_layers {G : Type*} [Group G] {P C T : Subgroup G}
    [IsCyclic T] [IsMulCommutative C] (hc : C ≤ P)
    (sq : ∀ z, z ∈ C ↔ ∃ x ∈ P, x ^ 2 = z)
    (conj : ∀ x ∈ C, ∀ y ∈ C, x ≠ 1 → y ≠ 1 → ∃ t ∈ T, t * x = y * t)
    (sep : ∀ x ∈ P, ∀ y ∈ P, x ^ 2 = y ^ 2 → ∃ z ∈ C, y = x * z)
    (a : pair P T) (ha : a ∈ Subgroup.derivedSeries (pair P T) 3) :
    ∀ x ∈ P, a.val x = x :=
  power_kernel hc sq conj sep a ha

variable [Finite F]

theorem coordinates (hπ : ∀ x : F, π (π x) ^ 3 = x)
    (a : pair (U (π := π) hπ) (H π))
    (ha : a ∈ Subgroup.derivedSeries (pair (U (π := π) hπ) (H π)) 4) :
    (∀ x y z : F, a.val (shift π x y z) = shift π x y z) ∧
    (∀ t : Fˣ, a.val (GI.Ree.diagonal π t) = GI.Ree.diagonal π t) := by
  have := H_cyclic π
  exact ⟨fun x y z => kernel (π := π) hπ a ha _ (shift_mem_U (π := π) hπ x y z),
    fun t => commutator_right a (Subgroup.derivedSeries_antitone _ (by decide : 1 ≤ 4) ha)
      _ (diagonal_mem_H π t)⟩

theorem subgroup_action (hπ : Twist π) (A : Subgroup (MulAut (group π)))
    (hu : ∀ a : A, (U hπ).map a.val.toMonoidHom = U hπ)
    (ht : ∀ a : A, (H π).map a.val.toMonoidHom = H π) :
    Subgroup.derivedSeries (restrict A (U hπ) hu).range 4 = ⊥ ∧
    Group.IsSolvable (restrict A (U hπ) hu).range := by
  suffices h : Subgroup.derivedSeries (restrict A (U hπ) hu).range 4 = ⊥ from ⟨h,⟨4,h⟩⟩
  have hle : A ≤ pair (U hπ) (H π) :=
    fun a ha => (mem_pair _ _ _).mpr ⟨hu ⟨a,ha⟩,ht ⟨a,ha⟩⟩
  let j := Subgroup.inclusion hle
  let p := restrict A (U hπ) hu
  rw [← Subgroup.map_derivedSeries_eq p.rangeRestrict_surjective,Subgroup.map_eq_bot_iff]
  intro a ha
  have h := kernel hπ (j a) (Subgroup.map_derivedSeries_le_derivedSeries j 4 ⟨a,ha,rfl⟩)
  exact MonoidHom.mem_ker.mpr (Subtype.ext (MulEquiv.ext fun x => Subtype.ext (h _ x.property)))

theorem weyl_step (hπ : Twist π) (w : group π)
    (hw : ∀ t ∈ H π, w * t * w⁻¹ = t⁻¹)
    (hc : Subgroup.centralizer (H π : Set (group π)) ≤ H π)
    (hg : ∀ a : MulAut (group π), (∀ x ∈ U hπ, a x = x) →
      (∀ t ∈ H π, a t = t) → a w = w → a = 1) :
    Subgroup.derivedSeries (pair (U hπ) (H π)) 5 = ⊥ := by
  have := H_cyclic π
  exact weyl_derived (by decide : 1 ≤ 4) (kernel hπ) hw hc hg

#print axioms fibers
#print axioms two_layers
#print axioms coordinates
#print axioms subgroup_action
#print axioms weyl_step
#print axioms GI.Height.OuterBudget.Opposite.abelian_step
#print axioms GI.Height.OuterBudget.Opposite.cyclic_orbit
#print axioms GI.Height.OuterBudget.Opposite.three_layer_kernel
#print axioms GI.Height.OuterBudget.SmallRee.cube_cosets
#print axioms GI.Height.OuterBudget.SmallRee.kernel
#print axioms GI.Height.OuterBudget.SmallRee.action_derived
#print axioms GI.Height.OuterBudget.SmallRee.action_solvable

end GI.Verification.ReeKernelAudit
