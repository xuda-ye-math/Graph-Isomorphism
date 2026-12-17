import GITheory.Group.Height.Outer.Wilson.Solvable

/-!
# Independent checks of the large Ree outer estimate

The interval and Bruhat statements below refer to the actual generated
group and both families of rotated root groups. The final checks range
over the explicit models and their allowed intermediate central covers.
-/

namespace GI.Verification.WilsonOuterAudit

open GI.Wilson GI.Height.OuterBudget GI.Height.OuterBudget.Opposite
open scoped commutatorElement

variable {F : Type} [Field F] [CharP F 2] [Finite F] {τ : F ≃+* F}
    (hτ : Twist τ)

theorem interval (i j : Fin 16) (hs : i.val < 8 ↔ j.val < 8) (h : i < j)
    (x y z t : F) :
    ⁅elem hτ i x y,elem hτ j z t⁆ ∈ ⨆ k, ⨆ _ : i < k ∧ k < j, X hτ k := by
  have hm := Subgroup.commutator_mem_commutator (elem_mem hτ i x y) (elem_mem hτ j z t)
  by_cases hi : i.val < 8
  · have hl : (⨆ k, ⨆ _ : k.val < 8 ∧ i < k ∧ k < j, X hτ k) ≤
        ⨆ k, ⨆ _ : i < k ∧ k < j, X hτ k :=
      iSup_le fun k => iSup_le fun hk => le_iSup_of_le k (le_iSup_of_le hk.2 le_rfl)
    exact hl (comm_positive hτ i j hi (hs.mp hi) h hm)
  have hl : (⨆ k, ⨆ _ : ¬ k.val < 8 ∧ i < k ∧ k < j, X hτ k) ≤
      ⨆ k, ⨆ _ : i < k ∧ k < j, X hτ k :=
    iSup_le fun k => iSup_le fun hk => le_iSup_of_le k (le_iSup_of_le hk.2 le_rfl)
  exact hl (comm_negative hτ i j hi (mt hs.mpr hi) h hm)

theorem decomposition (g : group τ) :
    ∃ x ∈ positive hτ, ∃ n ∈ N τ, ∃ y ∈ positive hτ, g = x*n*y :=
  bruhat_cells hτ g

theorem normalizer_and_sylow :
    Subgroup.normalizer (positive hτ : Set (group τ)) = positive hτ ⊔ H τ ∧
      ∃ S : Sylow 2 (group τ), S.toSubgroup = positive hτ :=
  ⟨positive_normalizer hτ,positive_sylow hτ⟩

theorem pair_action (hq : 4 ≤ Nat.card F) (a : MulAut (group τ)) :
    ∃ t : group τ, let b := MulAut.conj t * a
                  (positive hτ).map b.toMonoidHom = positive hτ ∧
                  (H τ).map b.toMonoidHom = H τ ∧
                  (negative hτ).map b.toMonoidHom = negative hτ := by
  obtain ⟨t,ht⟩ := normalize_pair_of_normalizer hτ (positive_normalizer hτ) a
  have hm := (mem_pair _ _ _).mp ht
  exact ⟨t,hm.1,hm.2,opposite_preserved hτ hq ⟨_,ht⟩⟩

theorem cover {T : Type} [Group T] [Finite T] (m : ℕ)
    (hc : Nat.card F = 2^(2*m+1)) (K : Subgroup (Ambient F))
    (hd : ⁅group (iterateFrobeniusEquiv F 2 (m+1)),
      group (iterateFrobeniusEquiv F 2 (m+1))⁆ ≤ K)
    (hk : K ≤ group (iterateFrobeniusEquiv F 2 (m+1))) (p : K →* T)
    (hp : Function.Surjective p) (hz : p.ker ≤ Subgroup.center K) : Low T :=
  Low.of_largeRee ⟨m,F,inferInstance,inferInstance,inferInstance,hc,K,hd,hk,p,hp,hz⟩

theorem all_standard (m : ℕ) :
    letI := GI.Wilson.finite (standard m)
    Low (standard m) := by
  let _ := GI.Wilson.finite (standard m)
  apply cover (F := GaloisField 2 (2*m+1)) m (GaloisField.card 2 _ (by omega))
    (standard m) (Subgroup.commutator_le_self _) le_rfl (MonoidHom.id _) Function.surjective_id
  exact fun x hx => (show x = 1 from hx) ▸ (Subgroup.center _).one_mem

end GI.Verification.WilsonOuterAudit

#print axioms GI.Wilson.shortMap_mul
#print axioms GI.Wilson.rootElt_mul
#print axioms GI.Wilson.rho_rootElt
#print axioms GI.Wilson.sigma_rootElt
#print axioms GI.Wilson.scale_rootElt
#print axioms GI.Wilson.rootElt_mem
#print axioms GI.Wilson.Binary.read_basis
#print axioms GI.Wilson.Binary.eval_xor
#print axioms GI.Wilson.Binary.word_eq
#print axioms GI.Wilson.Binary.checked
#print axioms GI.Wilson.Binary.positive_commutator
#print axioms GI.Wilson.orbit_closure
#print axioms GI.Wilson.orbit_commutator
#print axioms GI.Wilson.Interval.commutator
#print axioms GI.Wilson.comm_positive
#print axioms GI.Wilson.comm_negative
#print axioms GI.Wilson.bruhat_laws
#print axioms GI.Wilson.bruhat_cells
#print axioms GI.Wilson.positive_fixed
#print axioms GI.Wilson.opposite_preserved
#print axioms GI.Wilson.trivial_center
#print axioms GI.Wilson.RootData.kernel_three
#print axioms GI.Wilson.low
#print axioms GI.Height.OuterBudget.Low.of_largeRee
#print axioms GI.Verification.WilsonOuterAudit.interval
#print axioms GI.Verification.WilsonOuterAudit.decomposition
#print axioms GI.Verification.WilsonOuterAudit.normalizer_and_sylow
#print axioms GI.Verification.WilsonOuterAudit.pair_action
#print axioms GI.Verification.WilsonOuterAudit.cover
#print axioms GI.Verification.WilsonOuterAudit.all_standard
