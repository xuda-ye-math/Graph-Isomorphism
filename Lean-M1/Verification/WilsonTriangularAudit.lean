import GITheory.Group.Wilson.Action.Triangular.Factorization
import GITheory.Group.Wilson.Action.Triangular.Sylow

/-!
# Checks for the two large Ree flags

The extreme rows, powers and uniqueness checks are independent of
the Bruhat hypotheses. For the last check we require the laws and
a cell cover instead of a hypothesis about generators.
-/

namespace GI.Verification.WilsonTriangularAudit

open Wilson Wilson.Point Wilson.Triangular
open GI.Height.OuterBudget.Opposite

variable {F : Type*} [Field F] [CharP F 2] {τ : F ≃+* F} (hτ : Twist τ)

theorem extreme_rows (u : positive hτ) (v : negative hτ) (x : Space F) :
    u.val.val x p4 = x p4 ∧ v.val.val x m4 = x m4 := by
  constructor
  · apply positive_depth hτ u.property
    intro j hj
    exact False.elim ((level_le j).not_gt hj)
  apply negative_depth hτ v.property
  intro j hj
  exact False.elim ((Nat.sub_le 24 (level j)).not_gt hj)

theorem products (u u' : positive hτ) (v v' : negative hτ) :
    (u.val * u'.val⁻¹)^32 = 1 ∧ (v.val⁻¹ * v'.val)^32 = 1 :=
  ⟨positive_pow hτ ((positive hτ).mul_mem u.property ((positive hτ).inv_mem u'.property)),
   negative_pow hτ ((negative hτ).mul_mem ((negative hτ).inv_mem v.property) v'.property)⟩

theorem unique_factors (u u' : positive hτ) (v v' : negative hτ) (a b c d : Fˣ)
    (he : v.val * u.val * torusHom τ (a,b) = v'.val * u'.val * torusHom τ (c,d)) :
    v = v' ∧ u = u' ∧ a = c ∧ b = d := by
  let t : H τ := ⟨torusHom τ (a,b),torus_mem_H τ a b⟩
  let t' : H τ := ⟨torusHom τ (c,d),torus_mem_H τ c d⟩
  rw [mul_assoc,mul_assoc] at he
  have hd := triangular_injective hτ (a₁ := (v,u,t)) (a₂ := (v',u',t')) he
  obtain ⟨hv,hu,ht⟩ := Prod.ext_iff.mp hd |>.imp_right Prod.ext_iff.mp
  exact ⟨hv,hu,torus_injective τ (congrArg (fun e : H τ => e.val.val) ht)⟩

variable [Finite F]

theorem signed_root_test (i : Fin 16) (a b : F) :
    (i.val < 8 → elem hτ i a b ∈ positive hτ) ∧
    (8 ≤ i.val → elem hτ i a b ∈ negative hτ) :=
  ⟨fun hi => X_le_positive hτ hi (elem_mem hτ i a b),
   fun hi => X_le_negative hτ hi (elem_mem hτ i a b)⟩

theorem sylow_and_pair_of_cells (h : (datum hτ).Laws) (cells : (datum hτ).Cells) :
    (∃ S : Sylow 2 (group τ), S.toSubgroup = positive hτ) ∧
      Function.Surjective (project (positive hτ) (H τ)) := by
  have hn := datum_normalizer_of_cells hτ h cells
  exact ⟨positive_sylow_of_normalizer hτ hn,project_onto (normalize_pair_of_normalizer hτ hn)⟩

#print axioms Triangular.Depth.square
#print axioms Triangular.Depth.pow_eq_one
#print axioms Triangular.Depth.spin
#print axioms Triangular.roots_rising
#print axioms Triangular.root_depth
#print axioms positive_isPGroup
#print axioms negative_isPGroup
#print axioms positive_disjoint_negative
#print axioms positive_disjoint_negative_sup_H
#print axioms negative_disjoint_positive_sup_H
#print axioms positive_disjoint_H
#print axioms negative_disjoint_H
#print axioms H_normalizes_positive
#print axioms H_normalizes_negative
#print axioms positive_sup_H_inf_negative_sup_H
#print axioms triangular_injective
#print axioms datum_opposite_disjoint
#print axioms datum_separated
#print axioms datum_normalizer
#print axioms torus_coprime
#print axioms datum_sylow
#print axioms datum_pair_onto
#print axioms extreme_rows
#print axioms products
#print axioms unique_factors
#print axioms signed_root_test
#print axioms sylow_and_pair_of_cells

end GI.Verification.WilsonTriangularAudit
