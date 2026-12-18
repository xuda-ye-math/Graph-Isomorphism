import GITheory.Group.Height.Outer.Wilson.Datum.Laws
import GITheory.Group.Height.Outer.Geck.Bruhat.Normalizer

/-!
# Independent checks for the large Ree Bruhat datum

The torus is tested both on coordinate hyperplanes and on the positive
interval. The rank-one tests are stated at the two explicit indices.
The final check makes the two inputs to the normalizer theorem explicit.
-/

namespace GI.Verification.WilsonDatumAudit

open GI.Wilson

variable {F : Type*} [Field F] [CharP F 2] {τ : F ≃+* F}

theorem torus_iff_coordinates (hτ : Twist τ) (n : N τ) :
    n.val ∈ H τ ↔ ∀ (i : Fin 16) (x : Space F),
      n.val.val x (rootPoint i) = 0 ↔ x (rootPoint i) = 0 := by
  refine ⟨fun hn => RootMove.torus_step n hn,fun h => ?_⟩
  exact (rootPerm_kernel hτ n).mp ((rootPerm_spec τ n).unique h)

theorem positive_iff_torus (hτ : Twist τ) (n : N τ) :
    (∀ i : Fin 16, i.val < 8 → (rootPerm τ n i).val < 8) ↔
      ∃ a b, torus τ a b = n.val.val := by
  rw [← mem_H]
  refine ⟨rootPerm_stabilizer hτ n,fun h => ?_⟩
  rw [rootPerm_H τ n h]
  exact fun _ hi => hi

theorem half_turn_all (hτ : Twist τ) (i : Fin 16) :
    GI.Geck.Bruhat.conjSub (rotate τ ^ 4) (X hτ i) = X hτ (i+8) :=
  datum_turn_four hτ i

variable [Finite F]

theorem simple_cases (hτ : Twist τ) (x : group τ) (hx : x ≠ 1) :
    (x ∈ X hτ 8 → ∃ a ∈ X hτ 0, ∃ h ∈ H τ, ∃ b ∈ X hτ 0,
      x.val = a.val * rho F * h.val * b.val) ∧
    (x ∈ X hτ 15 → ∃ a ∈ X hτ 7, ∃ h ∈ H τ, ∃ b ∈ X hτ 7,
      x.val = a.val * sigma F * h.val * b.val) := by
  constructor
  · intro h
    obtain ⟨a,ha,t,ht,b,hb,he⟩ := datum_rank_one hτ ⟨0,by simp [datum]⟩ x h hx
    exact ⟨a,ha,t,ht,b,hb,congrArg Subtype.val he⟩
  intro h
  obtain ⟨a,ha,t,ht,b,hb,he⟩ := datum_rank_one hτ ⟨7,by simp [datum]⟩ x h hx
  exact ⟨a,ha,t,ht,b,hb,congrArg Subtype.val he⟩

theorem normalizer (hτ : Twist τ)
    (support : ∀ (i : (datum hτ).simple) (j : Fin 16),
      j.val < 8 → j ≠ i.val → ⁅X hτ i,X hτ j⁆ ≤ (datum hτ).rest i)
    (disjoint : Disjoint (datum hτ).opposite (datum hτ).U) :
    Subgroup.normalizer ((datum hτ).U : Set (group τ)) = (datum hτ).U ⊔ H τ :=
  (datum hτ).normalizer_U_of_cells (datum_laws_of_support hτ support)
    (datum_separated_of_disjoint hτ disjoint) (datum_cells_of_support hτ support)

#print axioms rootPoint_injective
#print axioms RootMove.unique
#print axioms rootPerm
#print axioms rootPerm_rhoN
#print axioms rootPerm_sigmaN
#print axioms rootPerm_neg
#print axioms N_normal_form
#print axioms rootPerm_kernel
#print axioms rootPerm_stabilizer
#print axioms rootPerm_action
#print axioms datum_flip
#print axioms datum_preserve
#print axioms datum_rank_one
#print axioms datum_generated
#print axioms datum_opposite
#print axioms datum_laws_of_support
#print axioms datum_cells_of_support
#print axioms datum_separated_of_disjoint
#print axioms torus_iff_coordinates
#print axioms positive_iff_torus
#print axioms half_turn_all
#print axioms simple_cases
#print axioms normalizer

end GI.Verification.WilsonDatumAudit
