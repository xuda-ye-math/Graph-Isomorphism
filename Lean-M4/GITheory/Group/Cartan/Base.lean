import GITheory.Group.Cartan.Weyl
import GITheory.Group.Geck.Certificate

/-!
# A base for every finite Cartan realization over the integers

Its simple roots and coroots are the original distinguished vectors.
Consequently the extracted Cartan matrix agrees with the one supplied
to the realization, along an explicit equivalence of index sets.
-/

noncomputable section
namespace GI.Cartan

open CartanMatrix
variable {n M N : Type*} [Fintype n] [DecidableEq n] [AddCommGroup M] [AddCommGroup N]
  (R : Realisation n ℤ M N)

def simple : n ↪ R.idx where
  toFun i := ⟨(R.sRoot i,R.sCoroot i),R.sPair_mem_idx i⟩
  inj' _ _ h := R.injective_sRoot (congrArg (fun t : R.idx => t.val.1) h)

def support : Finset R.idx := Finset.univ.map (simple R)

theorem simple_mem (i : n) : simple R i ∈ support R :=
  Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem root_range : R.toRootPairing.root '' (support R : Set R.idx) = Set.range R.sRoot := by
  rw [support,Finset.coe_map,Finset.coe_univ,Set.image_univ,← Set.range_comp]
  rfl

theorem coroot_range : R.toRootPairing.coroot '' (support R : Set R.idx) = Set.range R.sCoroot := by
  rw [support,Finset.coe_map,Finset.coe_univ,Set.image_univ,← Set.range_comp]
  rfl

def base : R.toRootPairing.Base where
  support := support R
  linearIndepOn_root := by
    rw [linearIndepOn_iff_image R.toRootPairing.root.injective.injOn,root_range,
      linearIndepOn_id_range_iff R.injective_sRoot]
    exact R.lin_ind_sRoot
  linearIndepOn_coroot := by
    rw [linearIndepOn_iff_image R.toRootPairing.coroot.injective.injOn,coroot_range,
      linearIndepOn_id_range_iff R.injective_sCoroot]
    exact R.lin_ind_sCoroot
  root_mem_or_neg_mem i := by
    rw [root_range]
    exact sign R i.property
  coroot_mem_or_neg_mem i := by
    rw [coroot_range]
    exact dual_sign R i.property

def indices : n ≃ (base R).support :=
  Equiv.ofBijective (fun i => ⟨simple R i,simple_mem R i⟩)
    ⟨fun _ _ h => (simple R).injective (congrArg Subtype.val h),by
      intro j
      obtain ⟨i,_,hi⟩ := Finset.mem_map.mp (show j.val ∈ support R from j.property)
      exact ⟨i,Subtype.ext hi⟩⟩

theorem cartan (i j : n) : (base R).cartanMatrix (indices R i) (indices R j) = R.matrix i j := by
  rw [Geck.cartan_pairing]
  change R.pairing (R.sRoot i) (R.sCoroot j) = _
  simp

theorem realized {r : ℕ} (R : Realisation (Fin r) ℤ M N) :
    Geck.HasCartan (base R) R.matrix := ⟨indices R,cartan R⟩

end GI.Cartan
end
