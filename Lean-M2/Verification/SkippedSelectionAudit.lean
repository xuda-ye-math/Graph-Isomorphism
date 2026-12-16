import GIReduce.Bound.Ordinary.TopPrincipal.Chief.Skipped

/-!
# Independent selection checks

The empty case excludes hidden active slots. Equal isomorphism types
on two skipped layers contribute both multiplicities. On the concrete
series, lift arbitrary slot values to one ambient element and propagate
a bound on the selected product to the full product.
-/

namespace GI.Verification.SkippedSelectionAudit

open GI.Vector.Source.Selection
open GI.Vector.Source.Selection.Series

section Abstract

variable {G I : Type} [Group G] [LinearOrder I] (C : Series G I) {A S : Finset I}

theorem empty_selection (h : C.Greedy A ∅) : A = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  apply (C.chief i).strict.not_ge
  intro g hg
  exact C.detects h i hi ⟨hg,(C.joint_ker _ g).mpr fun _ h => (Finset.notMem_empty _ h).elim⟩

theorem repeated_type [Finite G] (h : C.Greedy A S) (i j : I)
    (hi : i ∈ A \ S) (hj : j ∈ A \ S) (hne : i ≠ j) (e : C.T i ≃* C.T j) :
    (C.r i + C.r j) • ({groupClass (C.T i)} : Multiset GroupClass) ≤
      classWeight.total (C.P S ⧸ C.D S) := by
  have hsub : ({i,j} : Finset I) ⊆ A \ S := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hi
    exact (Finset.mem_singleton.mp hk).symm ▸ hj
  have he := groupClass_eq.mpr ⟨e⟩
  apply le_trans _ (C.skipped_types h)
  apply le_trans _ (Finset.sum_le_sum_of_subset hsub)
  rw [Finset.sum_pair hne,add_smul,he]

end Abstract

section Native

open GI.Vector.Affine

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief)

theorem simultaneous_conjugation
    (t : ∀ x : C.selectedSlots, C.activeSeries.slotType x) :
    ∃ g : N.G, ∀ (i : C.selectedLayers) (x : C.activeSeries.M i) (j : Fin (C.activeSeries.r i)),
      C.activeSeries.action i g x j = t ⟨i,j⟩ * x j * (t ⟨i,j⟩)⁻¹ := by
  obtain ⟨g,rfl⟩ := C.selectedRead_onto t
  exact ⟨g.val,C.selectedRead_coordinate g⟩

theorem embedding_respects_types (x : C.selectedSlots) :
    C.activeSeries.slotType (C.selectedEmbedding x) = C.activeSeries.slotType x := rfl

theorem source_charge {a e c : ℕ} (outer : Simple.OuterOrder.{0} c)
    (hs : (∏ x : C.selectedSlots, Simple.minIndex (C.activeSeries.slotType x)) ≤ a ^ e) :
    (∏ x : C.activeSlots, Simple.minIndex (C.activeSeries.slotType x)) ≤ a ^ (e * (257+c)) := by
  rw [pow_mul]
  exact (C.active_slot_product outer).trans (Nat.pow_le_pow_left hs _)

end Native

#print axioms slotEmbedding
#print axioms toD_onto
#print axioms read_onto
#print axioms read_action
#print axioms read_coordinate
#print axioms groupClass_eq
#print axioms joint_weight
#print axioms active_weight
#print axioms selected_weight
#print axioms skipped_types
#print axioms active_indices
#print axioms selected_indices
#print axioms skipped
#print axioms slotAction_ker
#print axioms D_le_ker
#print axioms quotientAction
#print axioms quotientProjection_ker
#print axioms outerEmbedding_injective
#print axioms quotientAction_ker_card
#print axioms quotientAction_ker_solvable
#print axioms slotMass_lower
#print axioms skipped_bits
#print axioms skipped_product
#print axioms slot_product
#print axioms skipped_log
#print axioms slot_product_solvable

open GI.Vector.Affine.Frame.Chief

#print axioms perfect_iff_nonabelian
#print axioms perfectModel_exists
#print axioms activeSeries
#print axioms activeSeries_positive
#print axioms selected_greedy
#print axioms selectedEmbedding
#print axioms selectedRead_onto
#print axioms selectedRead_coordinate
#print axioms active_slot_product
#print axioms empty_selection
#print axioms repeated_type
#print axioms simultaneous_conjugation
#print axioms embedding_respects_types
#print axioms source_charge

end GI.Verification.SkippedSelectionAudit
