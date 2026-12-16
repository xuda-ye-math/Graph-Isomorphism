import GITheory.Group.Height.Outer.PSp.Quotient.Index

/-!
# Independent audit of the index-four outer bound

Use the number of cosets and the pointwise formula for conjugation.
The quotient below is explicitly by the image of the conjugation map.
-/

namespace GI.Verify.OuterIndex

open GI.Height.OuterBudget.Symp
open scoped commutatorElement

local instance {T : Type*} [Group T] : (MulAut.conj (G := T)).range.Normal :=
  GI.Simple.inner_normal T

theorem expanded {T : Type*} [Group T] [Finite T] (U : Subgroup (MulAut T))
    (h : Nat.card (MulAut T ⧸ U) ≤ 4)
    (hc : ∀ a ∈ U, ∀ b ∈ U, ∃ t : T, ∀ x : T, (a * b * a⁻¹ * b⁻¹) x = t * x * t⁻¹) :
    Subgroup.derivedSeries (MulAut T ⧸ (MulAut.conj (G := T)).range) 4 = ⊥ ∧
      Group.IsSolvable (MulAut T ⧸ (MulAut.conj (G := T)).range) := by
  have hi : U.index ≤ 4 := by rwa [U.index_eq_card]
  have hm : ∀ a ∈ U, ∀ b ∈ U, ⁅a,b⁆ ∈ GI.Simple.inner T := by
    intro a ha b hb
    obtain ⟨t,ht⟩ := hc a ha b hb
    exact ⟨t,MulEquiv.ext fun x => (ht x).symm⟩
  exact ⟨derived_of_index U hi hm,solvable_of_index U hi hm⟩

theorem heights {T : Type} [Group T] [Finite T] (U : Subgroup (MulAut T))
    (h : Nat.card (MulAut T ⧸ U) ≤ 4)
    (hc : ∀ a ∈ U, ∀ b ∈ U, ∃ t : T, ∀ x : T, (a * b * a⁻¹ * b⁻¹) x = t * x * t⁻¹) :
    GI.Height.height (MulAut T ⧸ (MulAut.conj (G := T)).range) ≤ 4 ∧
      ∀ D : Subgroup (MulAut T ⧸ (MulAut.conj (G := T)).range), GI.Height.height D ≤ 4 := by
  have hd := (expanded U h hc).1
  exact ⟨GI.Height.height.le_iff.mpr (GI.Height.At.derived hd),
    fun D => GI.Height.height.le_iff.mpr (GI.Height.At.derived_subgroup hd D)⟩

#check solvable_of_index
#check derived_of_index
#print axioms perm_derived_three
#print axioms derived_three_le_of_index
#print axioms derived_of_index
#print axioms solvable_of_index
#print axioms height_of_index
#print axioms fits_of_index
#print axioms low_of_index
#print axioms expanded
#print axioms heights

end GI.Verify.OuterIndex
