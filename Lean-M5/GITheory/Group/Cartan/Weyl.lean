import GITheory.Group.Cartan.Sign

/-!
# The signs of root and coroot coordinates

The coordinate calculation for a simple reflection propagates to
the entire Weyl group. Applied also to the transpose realization it
supplies both positivity axioms of a root-pairing base.
-/

noncomputable section
namespace GI.Cartan

open CartanMatrix
variable {n M N : Type*} [Fintype n] [DecidableEq n] [AddCommGroup M] [AddCommGroup N]
  (R : Realisation n ℤ M N)

def vector (c : n → ℤ) : M := ∑ j, c j • R.sRoot j

theorem vector_simple (i : n) : vector R (Pi.single i 1) = R.sRoot i := by
  simp [vector]

theorem reflect_vector (c : n → ℤ) (i : n) :
    R.reflection i (vector R c) = vector R (move R.matrix i c) := by
  have ht : R.pairing (vector R c) (R.sCoroot i) = pairing R.matrix c i := by
    simp [vector,pairing]
  rw [R.reflection_apply,ht]
  simp [vector,move,sub_smul]

theorem admissible_image {d : n → ℤ} (h : Metric R.matrix d)
    {w : (M ≃ₗ[ℤ] M) × (N ≃ₗ[ℤ] N)} (hw : w ∈ R.weylGroup)
    {u : ℤ} {c : n → ℤ} (hc : Admissible R.matrix d u c) :
    ∃ v, Admissible R.matrix d u v ∧ w.1 (vector R c) = vector R v := by
  induction hw using CartanMatrix.Realisation.weylGroup.induction generalizing c with
  | mem i => exact ⟨_,h.preserve hc i,reflect_vector R c i⟩
  | one => exact ⟨_,hc,rfl⟩
  | mul x y _ _ ix iy =>
    obtain ⟨v,hv,hv'⟩ := iy hc
    obtain ⟨z,hz,hz'⟩ := ix hv
    exact ⟨z,hz,(congrArg x.1 hv').trans hz'⟩

theorem vector_mem (c : n → ℤ) (hc : ∀ i, 0 ≤ c i) :
    vector R c ∈ AddSubmonoid.closure (Set.range R.sRoot) := by
  apply AddSubmonoid.sum_mem
  intro i _
  rw [← Int.toNat_of_nonneg (hc i),natCast_zsmul]
  exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self i)) _

theorem sign {p : M × N} (hp : p ∈ R.idx) :
    p.1 ∈ AddSubmonoid.closure (Set.range R.sRoot) ∨
    -p.1 ∈ AddSubmonoid.closure (Set.range R.sRoot) := by
  obtain ⟨d,h⟩ := metric R.isCartan
  obtain ⟨w,hw,i,rfl⟩ := hp
  obtain ⟨v,hv,he⟩ := admissible_image R h hw (h.initial i)
  rw [vector_simple] at he
  dsimp only
  rw [he]
  rcases hv.sign with h|h
  · exact Or.inl (vector_mem R v h)
  · right
    have ht : vector R (-v) = -vector R v := by simp [vector]
    rw [← ht]
    exact vector_mem R _ (fun j => neg_nonneg.mpr (h j))

theorem dual_sign {p : M × N} (hp : p ∈ R.idx) :
    p.2 ∈ AddSubmonoid.closure (Set.range R.sCoroot) ∨
    -p.2 ∈ AddSubmonoid.closure (Set.range R.sCoroot) := by
  have ht : (p.2,p.1) ∈ R.flip.idx := by rw [R.flip_idx]; exact ⟨p,hp,rfl⟩
  exact sign R.flip ht

end GI.Cartan
end
