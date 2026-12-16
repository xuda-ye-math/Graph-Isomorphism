import GITheory.Group.Height.Outer.Geck.Diagram.Unique.NormalForm
import GITheory.Group.Height.Outer.Geck.Diagram.Unique.Block

/-!
# Checks for the split Bruhat normal form and orbit products

These checks retain arbitrary coefficient fields. They test the entire
zero-weight block, the trivial cell and both directions of the description
of an orbit block, including changes of frame.
-/

namespace GI.Verification.GeckUniqueAudit

open RootPairing GI.Geck GI.Geck.Bruhat
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base} [Fintype ι] [P.IsReduced]
    {K : Type*} [Field K] {u v g : Rep b K}

theorem cartan_block (hu : u ∈ (splitDatum b K).U) (hv : v ∈ (splitDatum b K).U)
    (n : monomial b K) (i j : b.support) :
    matrix (u * n.val) (.inl i) (.inl j) = matrix (n.val * v) (.inl i) (.inl j) := by
  have he : weight b (.inl i) = weylHom b K n • weight b (.inl j) := by simp
  exact (upper_left_entry hu (moves_of_mem n) _ _ he).trans
    (upper_right_entry hv (moves_of_mem n) _ _ he).symm

theorem trivial_intersection :
    Disjoint (splitDatum b K).U (monomial b K) := by
  refine Subgroup.disjoint_def.mpr ?_
  intro x hx hn
  have he := monomial_unique hx (splitDatum b K).U.one_mem 1 ⟨x,hn⟩
    (show x * (1 : Rep b K) = x * 1 from rfl)
  exact (congrArg Subtype.val he).symm

theorem positive_iff_middle_one (hu : u ∈ (splitDatum b K).U)
    (hv : v ∈ (splitDatum b K).U) (n : monomial b K) :
    u * n.val * v ∈ (splitDatum b K).U ↔ n = 1 := by
  constructor
  · intro hg
    exact cell_monomial_unique hu hv (splitDatum b K).U.one_mem hg n 1 (by simp)
  rintro rfl
  simpa using (splitDatum b K).U.mul_mem hu hv

theorem positive_cell (hu : u ∈ (splitDatum b K).U) (hv : v ∈ (splitDatum b K).U)
    (hg : g ∈ (splitDatum b K).U) (n : monomial b K)
    (hn : n.val⁻¹ * u * n.val ∈ (splitDatum b K).opposite) (he : u * n.val * v = g) :
    u = 1 ∧ n = 1 ∧ v = g :=
  cell_unique hu hv (splitDatum b K).U.one_mem hg n 1 hn (by simp) (by simpa using he)

theorem orbitBlock_iff {e : ℕ} (h : TwistedType b e) (D : Diagram b) (O : Orb D)
    (C : ∀ i, Frame b K i) (L : List ι) (hn : L.Nodup)
    (hm : ∀ i, i ∈ L ↔ i ∈ O.val) :
    g ∈ orbitBlock D K O ↔ ∃ f : ι → K, g = (L.map (fun i => (C i).element (f i))).prod := by
  refine ⟨block_product_frame h D K O C L hn hm g, ?_⟩
  rintro ⟨f,rfl⟩
  refine (orbitBlock D K O).list_prod_mem ?_
  intro y hy
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
  exact root_le_orbitBlock D K O ((hm i).mp hi)
    (Frame.root_le_root (C i) (frame b K i) ⟨f i,rfl⟩)

#print axioms column_nonzero
#print axioms upper_height_le
#print axioms upper_left_entry
#print axioms upper_right_entry
#print axioms relative_weyl_one
#print axioms monomial_unique
#print axioms cell_monomial_unique
#print axioms cell_unique
#print axioms transport_positive_part
#print axioms cell_exists
#print axioms Frame.cancel_right
#print axioms split_positive_partition
#print axioms split_monomial_existsUnique
#print axioms split_cell_existsUnique
#print axioms commuting_subgroups_product
#print axioms block_commute
#print axioms block_product_root
#print axioms block_product_frame
#print axioms block_product
#print axioms cartan_block
#print axioms trivial_intersection
#print axioms positive_iff_middle_one
#print axioms positive_cell
#print axioms orbitBlock_iff

end GI.Verification.GeckUniqueAudit
