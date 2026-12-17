import GITheory.Group.Height.Outer.Geck.Diagram.Action.Support

/-!
# Independent checks for the folded Weyl action

Check the permutation kernel in the original Weyl group, the sign
test directly on absolute roots and the finite-field order bound.
-/

namespace GI.Verify.GeckFoldedAction

open RootPairing GI.Geck GI.Geck.Bruhat
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι] [P.IsReduced] {b : P.Base} {K : Type*} [Field K] [Finite K]
  (D : Diagram b) (τ : RingAut K)

theorem absolute_kernel (n : fixedN D τ) :
    (foldedDatum D τ).σ n = 1 ↔ weylHom b K ⟨n.val,n.property.1⟩ = 1 := by
  rw [folded_kernel D τ n,← mem_diagonal_iff]
  exact ⟨fun h => h.1,fun h => ⟨h,n.property.2⟩⟩

theorem sign_test (n : fixedN D τ) :
    n.val ∈ fixedH D τ ↔ ∀ i, b.IsPos i → b.IsPos (fixedPerm D τ n i) := by
  constructor
  · intro h i hi
    have he := (absolute_kernel D τ n).mp ((folded_kernel D τ n).mpr h)
    rwa [fixedPerm_apply,he,map_one,Equiv.Perm.one_apply]
  intro h
  exact (folded_kernel D τ n).mp ((absolute_kernel D τ n).mpr (weyl_eq_one_of_pos b h))

theorem torus_order {e : ℕ} (h : TwistedType b e) :
    Nat.card (fixedH D τ) ∣ (Nat.card K - 1) ^ Nat.card ι := by
  obtain ⟨s⟩ := twisted_coloring h
  exact (folded_H_card_dvd D τ).trans (diagonal_card_dvd s K)

theorem opposite_disjoint {O R : Orb D} (ho : b.IsPos O.rep) (hr : ¬ b.IsPos R.rep) :
    Disjoint (fixedBlock D τ R) (fixedBlock D τ O) :=
  (split_disjoint b K).mono (fixedBlock_le_opposite D τ hr) (fixedBlock_le_U D τ ho)

#print axioms absolute_kernel
#print axioms sign_test
#print axioms torus_order
#print axioms opposite_disjoint
#print axioms orb_map_congr
#print axioms orb_rep_height
#print axioms fixedPerm_commute
#print axioms folded_σ_orb
#print axioms folded_neg_orb
#print axioms folded_pos_orb
#print axioms fixedPerm_mem
#print axioms folded_conj_block
#print axioms folded_conj_fixedBlock
#print axioms folded_stabilizer
#print axioms folded_kernel
#print axioms folded_action
#print axioms orbitBlock_le_U
#print axioms orbitBlock_le_opposite
#print axioms fixedBlock_le_U
#print axioms fixedBlock_le_opposite
#print axioms folded_U_le_fixed
#print axioms folded_opposite_le_fixed
#print axioms folded_disjoint
#print axioms folded_isPGroup
#print axioms folded_H_abelian
#print axioms folded_H_card_dvd
#print axioms folded_torus_prime

end GI.Verify.GeckFoldedAction
