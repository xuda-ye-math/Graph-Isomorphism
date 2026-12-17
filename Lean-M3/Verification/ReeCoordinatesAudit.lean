import GITheory.Group.Ree.Action.Coordinates.Central
import GITheory.Group.Ree.Action.Coordinates.Generate
import GITheory.Group.Ree.Action.Coordinates.Normal
import GITheory.Group.Ree.Action.Coordinates.Power

/-!
# Independent checks of the small Ree coordinates

The checks include the degree-one field and specialize the matrix
computations to each odd extension degree without a twist hypothesis.
-/

namespace GI.Verify.ReeCoordinates

open GI.Ree
open scoped commutatorElement

variable {F : Type*} [Field F] [CharP F 3] {π : F ≃+* F}

theorem generator_commutator (hπ : Twist π) (x y : F) :
    ⁅(alpha_unit π x).unit,(beta_unit π y).unit⁆ = center π (x*y) := by
  have h := shift_commutator_V hπ x 0 0 y 0
  rw [shift_root] at h
  have e := congrArg (group π).subtype h
  rw [map_commutatorElement] at e
  change ⁅(shift π x 0 0).val,(shift π 0 y 0).val⁆ = (root π (x*y)).val at e
  rwa [shift_alpha_val,shift_beta_val] at e

theorem structure_of_standard (m : ℕ) :
    ∃ N A C : Subgroup (standard m),
      IsPGroup 3 N ∧ Nat.card N = (3^(2*m+1))^3 ∧ Nat.card A = (3^(2*m+1))^2 ∧
      Nat.card C = 3^(2*m+1) ∧ C ≤ A ∧ A ≤ N ∧ IsMulCommutative A ∧
      ⁅N,A⁆ = C ∧ N ⊓ Subgroup.centralizer (N : Set (standard m)) = C ∧
      (∃ g ∈ N, orderOf g = 9) ∧ (∀ g ∈ N, g ^ 3 = 1 ↔ g ∈ A) := by
  let E := GaloisField 3 (2*m+1)
  have hq : Nat.card E = 3^(2*m+1) := GaloisField.card 3 (2*m+1) (by omega)
  have hp := iterate_twist m hq
  refine ⟨U hp,V hp,Z _,U_isPGroup hp,?_,?_,?_,Z_le_V hp,V_le_U hp,V_abelian hp,
    commutator_U_V hp,center_U hp,?_,fun _ hg => (mem_V_iff_cube hp hg).symm⟩
  · exact (U_card hp).trans (congrArg (· ^ 3) hq)
  · exact (V_card hp).trans (congrArg (· ^ 2) hq)
  · exact (Z_card _).trans hq
  · exact ⟨_,shift_mem_U hp 1 0 0,orderOf_shift hp one_ne_zero 0 0⟩

theorem generator_test (hπ : Twist π) (a : MulAut (group π))
    (hu : ∀ x y z, a (shift π x y z) = shift π x y z)
    (hh : ∀ t, a (GI.Ree.diagonal π t) = GI.Ree.diagonal π t)
    (hw : a (weyl π) = weyl π) : a = 1 := by
  refine generation hπ a ?_ ?_ hw
  · rintro _ ⟨x,y,z,rfl⟩
    exact hu x y z
  intro d hd
  obtain ⟨t,rfl⟩ := (mem_H π d).mp hd
  exact hh t

#print axioms generator_commutator
#print axioms structure_of_standard
#print axioms generator_test
#print axioms shift_matrix
#print axioms shift_injective
#print axioms shift_mul
#print axioms shift_inv
#print axioms shift_cube
#print axioms shift_nine
#print axioms orderOf_shift
#print axioms U_isPGroup
#print axioms U_card
#print axioms V_card
#print axioms Z_card
#print axioms scale_shift
#print axioms upper_U
#print axioms diagonal_U
#print axioms normalizes_H
#print axioms disjoint_U_H
#print axioms mem_V_iff_cube
#print axioms mem_V_iff_commute
#print axioms mem_Z_iff_commute
#print axioms center_U
#print axioms commutator_U_V
#print axioms U_H_weyl_generate
#print axioms generation

end GI.Verify.ReeCoordinates
