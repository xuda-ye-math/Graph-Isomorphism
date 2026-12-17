import GIReduce.Bound.Ordinary.TopPrincipal.Selection.SplitFamily
import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Chain

/-!
# Independent checks for matrix factors on selected slots

Use the selection returned on the final frame of the computed chain.
Require generator equality, pairwise commutation, exact dimensions and
order bounds for all selected simple factors at once. Also test equality
of projective classes and the rank of an arbitrary system of lifts.
-/

namespace GI.Verification.SlotSplitAudit

open GI.Vector.Affine GI.Vector.Affine.Frame Module TensorProduct

variable {p d a : ℕ} [Fact p.Prime] {P : Type} [Fintype P]

theorem computed [DecidableEq P] (N : Frame.{0,0} p P d)
    (h : Simple.ExceptionalAut.{0} d a) (R : ℕ) (hs : N.action.Simple) (hn : 0 < N.dimension) :
    let C := (N.chain h R hs hn).result
    let M := C.last.child
    ∃ z : Frame.Selection C.packed,
      Fintype.card z.family.I ≤ Nat.log 2 M.action.weight ∧
      ∀ (E : Type) [Field E] [Algebra M.powerBase.K E],
        let ρ := FourthPower.change E M.powerBase.representation
        ∃ (n : z.family.I → ℕ)
          (f : ∀ i, End E (Fin (n i) → E) →ₐ[E] End E (E ⊗[M.powerBase.K] M.V)),
          (∏ i, n i) ≤ finrank E (E ⊗[M.powerBase.K] M.V) ∧
          (∀ i, 2 ≤ n i ∧ n i ^ 2 = M.action.slotDegree (z.family.U i) ∧
            n i ^ 2 ≤ Nat.card (z.family.T i) ∧ Function.Injective (f i) ∧
            (f i).range = Algebra.adjoin E
              (Set.range fun u : z.family.U i => ρ.act u.val)) ∧
          ∀ i j, i ≠ j → ∀ x y, f i x * f j y = f j y * f i x := by
  intro C M
  obtain ⟨z⟩ := N.chain_selection h R hs hn
  have he := M.commutant_field C.last.simple C.last.positive
  refine ⟨z,z.family.count_weight z.commute he,?_⟩
  intro E _ _ ρ
  choose n f hn hd hi hr using fun i => (z.family.slot i).split he E
  refine ⟨n,f,?_,?_,?_⟩
  · rw [finrank_baseChange,M.powerBase_dimension he]
    exact z.family.product_weight z.commute he (fun i => (hd i).le)
  · intro i
    exact ⟨hn i,hd i,(hd i).trans_le ((z.family.slot i).degree_le_card he),hi i,hr i⟩
  · intro i j hij x y
    apply z.family.change_commute z.commute E i j hij
    · rw [← hr i]
      exact ⟨x,rfl⟩
    · rw [← hr j]
      exact ⟨y,rfl⟩

theorem lifts {N : Frame.{0,0} p P d} (s : N.SelectedSlot)
    (hs : N.action.Simple) (E : Type) [Field E] [Algebra N.powerBase.K E]
    (r : s.T → s.U) (hr : ∀ t, s.π (r t) = t) :
    let ρ := FourthPower.change E N.powerBase.representation
    (∀ u v : s.U, s.π u = s.π v ↔ ∃ c : Eˣ, ρ.act u.val = (c : E) • ρ.act v.val) ∧
    (Algebra.adjoin E (Set.range fun u : s.U => ρ.act u.val)).toSubmodule =
      Submodule.span E (Set.range fun t => ρ.act (r t).val) ∧
    finrank E (Submodule.span E (Set.range fun t => ρ.act (r t).val)) =
      N.action.slotDegree s.U := by
  have he := N.commutant_field hs (N.dimension_pos_iff.mpr s.nontrivial)
  exact ⟨s.same_class_iff he E,s.representative_span he E r hr,s.representative_rank he E r hr⟩

theorem empty {N : Frame.{0,0} p P d} (hs : N.action.Simple) (hn : 0 < N.dimension) :
    (∏ _ : (SlotFamily.empty N).I, (2 : ℕ)) ≤ N.action.weight := by
  exact (SlotFamily.empty N).product_weight (fun i => Empty.elim i) (N.commutant_field hs hn)
    (n := fun _ => 2) (fun i => Empty.elim i)

#print axioms SlotMatrix.matrix
#print axioms SlotMatrix.tensorMatrix
#print axioms SlotMatrix.extend
#print axioms SelectedSlot.nontrivial
#print axioms SelectedSlot.native_matrix
#print axioms SelectedSlot.native_scalar
#print axioms SelectedSlot.split
#print axioms SelectedSlot.change_scalar_iff
#print axioms SelectedSlot.same_class_iff
#print axioms SelectedSlot.representative_span
#print axioms SelectedSlot.representative_rank
#print axioms SelectedSlot.degree_le_card
#print axioms SlotFamily.change_commute
#print axioms SlotFamily.degree_weight
#print axioms SlotFamily.product_weight
#print axioms SlotFamily.count_weight
#print axioms computed
#print axioms lifts
#print axioms empty

end GI.Verification.SlotSplitAudit
