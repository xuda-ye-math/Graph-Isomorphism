import GITheory.Auxiliary.SingleExponential.Central.Motion
import GITheory.Auxiliary.SingleExponential.Central.Kronecker

/-!
# Reading a tensor embedding and a motion by coordinates

The one-coordinate embedding tests the unchanged coordinates.
For a motion the permutation matrix uses the inverse permutation in
its row index, so each target coordinate is tested against the source
in the column index.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central.Tensor

variable {F I J : Type} [Field F]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem embedded (i : I) (A : GL J F) (s t : I → J) :
    slot i A s t = if ∀ j, j ≠ i → s j = t j then A (s i) (t i) else 0 := by
  rw [factor]
  split
  · rename_i h
    rw [Finset.prod_eq_one,mul_one]
    intro j hj
    rw [h j (Finset.mem_erase.mp hj).1,Matrix.one_apply_eq]
  rename_i h
  obtain ⟨j,hj⟩ := not_forall.mp h
  obtain ⟨hne,hst⟩ := Classical.not_imp.mp hj
  apply mul_eq_zero_of_right
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne,Finset.mem_univ j⟩)
    (Matrix.one_apply_ne hst)

theorem permuted (F : Type) [Field F] (σ : Equiv.Perm I) (s t : I) :
    permutation F σ s t = if s = σ t then 1 else 0 := by
  change ((σ⁻¹).toPEquiv.toMatrix : Matrix I I F) s t = _
  rw [PEquiv.toMatrix_toPEquiv_apply,Pi.single_apply]
  simp only [Equiv.Perm.inv_def,Equiv.eq_symm_apply,eq_comm]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem moved (σ : Equiv.Perm I) (u : I → Equiv.Perm J) (s t : I → J) :
    s = move σ u t ↔ ∀ i, s (σ i) = u i (t i) := by
  refine ⟨fun h i => h ▸ move_at σ u t i,fun h => ?_⟩
  funext j
  obtain ⟨i,rfl⟩ := σ.surjective j
  exact (h i).trans (move_at σ u t i).symm

theorem combined (A : GL I F) (B : GL J F) (s t : I × J) :
    two (A,B) s t = A s.1 t.1 * B s.2 t.2 := rfl

end GI.Auxiliary.SingleExponential.Central.Tensor
