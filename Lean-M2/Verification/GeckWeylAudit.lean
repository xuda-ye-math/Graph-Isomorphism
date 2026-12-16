import GITheory.Group.Height.Outer.Geck.Weyl.Scale
import GITheory.Group.Height.Outer.Geck.Weyl.Center

/-!
# Independent checks for the Geck Weyl action

Use the original root operators to check the signed word. Then test
the kernel, its index and the scaled root elements without choosing
a positive or negative simple-root presentation of the frame.
-/

namespace GI.Verify.GeckWeyl

open RootPairing GI.Geck GI.Geck.Bruhat
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι] [P.IsReduced] {b : P.Base} {K : Type*} [Field K]

theorem signed_word (i : b.support) (k : ι) (K : Type*) [Field K] :
    ∃ ε : K, (ε = 1 ∨ ε = -1) ∧ ∀ (c : Kˣ) (x : Index b → K),
      (positive i c.val * negative i (-c.val⁻¹) * positive i c.val) x (.inr k) =
        c.val ^ P.pairing k i * (ε * x (.inr (P.reflectionPerm i k))) :=
  ⟨_,neg_one_pow_eq_or K (P.chainTopCoeff i k),fun c x => weyl_root i c x k⟩

theorem all_weyl_elements (b : P.Base) (K : Type*) [Field K] (w : P.weylGroup) :
    ∃ g ∈ group b K, ∀ i j, matrix g i j ≠ 0 → weight b i = w • weight b j := by
  obtain ⟨g,rfl⟩ := weylHom_surjective b K w
  exact ⟨g.val,monomial_le b K g.property,moves_of_mem g⟩

theorem kernel_test (h : SplitType b ∨ ∃ e, TwistedType b e) (g : monomial b K) :
    weylHom b K g = 1 ↔ ∀ i j, i ≠ j → matrix g.val i j = 0 := by
  obtain ⟨s⟩ : Nonempty (Coloring b) := by
    rcases h with h|⟨_,h⟩
    · exact split_coloring h
    · exact twisted_coloring h
  constructor
  · intro he i j hij
    rw [diagonal_matrix s ((mem_diagonal_iff g).mpr he),Matrix.diagonal_apply_ne _ hij]
  intro hd
  apply (moves_of_mem g).unique
  intro i j he
  rw [show i = j from Classical.byContradiction fun h => he (hd i j h),one_smul]

theorem frame_torus (h : SplitType b ∨ ∃ e, TwistedType b e)
    {j : ι} (C : Frame b K j) (i : b.support) (c : Kˣ) (a : K) :
    torus i c * C.element a * (torus i c)⁻¹ =
      C.element (c.val ^ P.pairing j i * a) := by
  obtain ⟨s⟩ : Nonempty (Coloring b) := by
    rcases h with h|⟨_,h⟩
    · exact split_coloring h
    · exact twisted_coloring h
  have he := Frame.conj_element s C ⟨_,torus_mem_diagonal i c⟩ a
  rwa [rootCharacter_torus,Units.val_zpow_eq_zpow_val] at he

theorem diagonal_faithful (s : Coloring b) (d : Bruhat.diagonal b K)
    (h : ∀ i, d.val * (frame b K i).element 1 * d.val⁻¹ = (frame b K i).element 1) :
    d = 1 := by
  apply rootCharacter_injective s
  intro i
  rw [map_one]
  exact ((splitWeights s K).fixes_one_iff i d).mp (h i)

theorem center_via_coordinates [Finite K] (s : Coloring b) (hq : 4 ≤ Nat.card K)
    (h : (splitDatum b K).Laws)
    (hd : Disjoint (splitDatum b K).opposite (splitDatum b K).U)
    (cu : ((splitWeights s K).reindex (fun i : {i // b.IsPos i} => i.val)).Coordinates
      (splitDatum b K).U) : Subgroup.center (group b K) = ⊥ :=
  split_center s h hd (cu.centralizer_of_squares (fun i => split_squares s K i.val) (fun _ => hq))

#print axioms center_via_coordinates
#print axioms split_normalizer_product
#print axioms diagonal_eq_one_of_central
#print axioms split_center
#print axioms signed_word
#print axioms all_weyl_elements
#print axioms kernel_test
#print axioms frame_torus
#print axioms diagonal_faithful
#print axioms weyl_mem
#print axioms torus_mem
#print axioms weyl_cartan
#print axioms weyl_left
#print axioms weyl_axis
#print axioms weyl_other
#print axioms weyl_root
#print axioms weyl_right
#print axioms rootString_exists
#print axioms RootString.weyl_at
#print axioms binomialStep_weyl
#print axioms torus_left
#print axioms torus_right
#print axioms rank_one
#print axioms torus_positive
#print axioms torus_negative
#print axioms monomial_le
#print axioms torus_moves
#print axioms weyl_moves
#print axioms moves_of_mem
#print axioms weylHom_weyl
#print axioms weylHom_torus
#print axioms weylHom_surjective
#print axioms mem_diagonal_iff
#print axioms monomial_normalizes_diagonal
#print axioms split_coloring
#print axioms twisted_coloring
#print axioms Coloring.acts
#print axioms diagonal_left
#print axioms diagonal_right
#print axioms diagonal_matrix
#print axioms diagonal_abelian
#print axioms diagonal_injective
#print axioms diagonal_card_dvd
#print axioms rootCharacter_torus
#print axioms rootCharacter_injective
#print axioms diagonalCharacter_pull
#print axioms Frame.read_diagonal
#print axioms Frame.conj_element
#print axioms split_squares
#print axioms split_sides

end GI.Verify.GeckWeyl
