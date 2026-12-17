import CFSG.Blueprint.Chevalley
import GITheory.Group.Cartan.Positive
import GITheory.Group.Cartan.Base
import GITheory.Group.Geck.Types

/-!
# The six integral Cartan realisations in the adjoint catalogue

The external Cartan matrix indexes coroots by rows. The internal
root pairing indexes them by columns. Transposition accounts for
this convention even for the two non-simply-laced types. Each test
below is a factorisation over the integers with positive weights.
-/

noncomputable section
namespace GI.Simple.GeckBridge

open _root_.CFSG.Blueprint.Chevalley
open Matrix

private def check {r : ℕ} (A L : Matrix (Fin r) (Fin r) ℤ) (d w : Fin r → ℤ) : Bool :=
  (List.finRange r).all fun i =>
    decide (A i i = 2 ∧ L i i ≠ 0 ∧ 0 < d i ∧ 0 < w i) &&
    (List.finRange r).all fun j =>
      decide ((i ≠ j → A i j ≤ 0) ∧ (A i j = 0 ↔ A j i = 0) ∧
        (j < i → L i j = 0) ∧ d i * A i j = ∑ k, L k i * w k * L k j)

private theorem finite_of_check {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (L : Matrix (Fin r) (Fin r) ℤ) (d w : Fin r → ℤ) (h : check A L d w = true) :
    A.IsFiniteCartan := by
  apply Cartan.Test.finite (L := L) (d := d) (w := w)
  simpa only [check, List.all_eq_true, List.mem_finRange, forall_const, Bool.and_eq_true,
    decide_eq_true_eq, and_assoc, Cartan.Test] using h

private theorem finite_G2 : (Tag.G2.cartanᵀ).IsFiniteCartan := by
  apply finite_of_check (L := !![2, -3;
      0, 1]) (d := ![2, 6]) (w := ![1, 3])
  decide +kernel

private theorem finite_F4 : (Tag.F4.cartanᵀ).IsFiniteCartan := by
  apply finite_of_check (L := !![2, -1, 0, 0;
      0, 3, -4, 0;
      0, 0, 2, -3;
      0, 0, 0, 1]) (d := ![6, 6, 12, 12]) (w := ![3, 1, 2, 6])
  decide +kernel

private theorem finite_D4 : (Tag.D4.cartanᵀ).IsFiniteCartan := by
  apply finite_of_check (L := !![2, 0, -1, 0;
      0, 2, -1, 0;
      0, 0, 1, -1;
      0, 0, 0, 1]) (d := ![2, 2, 2, 2]) (w := ![1, 1, 2, 2])
  decide +kernel

private theorem finite_E6 : (Tag.E6.cartanᵀ).IsFiniteCartan := by
  apply finite_of_check (L := !![2, 0, -1, 0, 0, 0;
      0, 2, 0, -1, 0, 0;
      0, 0, 3, -2, 0, 0;
      0, 0, 0, 5, -6, 0;
      0, 0, 0, 0, 4, -5;
      0, 0, 0, 0, 0, 1]) (d := ![60, 60, 60, 60, 60, 60]) (w := ![30, 30, 10, 2, 3, 45])
  decide +kernel

private theorem finite_E7 : (Tag.E7.cartanᵀ).IsFiniteCartan := by
  apply finite_of_check (L := !![2, 0, -1, 0, 0, 0, 0;
      0, 2, 0, -1, 0, 0, 0;
      0, 0, 3, -2, 0, 0, 0;
      0, 0, 0, 5, -6, 0, 0;
      0, 0, 0, 0, 4, -5, 0;
      0, 0, 0, 0, 0, 3, -4;
      0, 0, 0, 0, 0, 0, 1]) (d := ![60, 60, 60, 60, 60, 60, 60]) (w := ![30, 30, 10, 2, 3, 5, 40])
  decide +kernel

private theorem finite_E8 : (Tag.E8.cartanᵀ).IsFiniteCartan := by
  apply finite_of_check (L := !![2, 0, -1, 0, 0, 0, 0, 0;
      0, 2, 0, -1, 0, 0, 0, 0;
      0, 0, 3, -2, 0, 0, 0, 0;
      0, 0, 0, 5, -6, 0, 0, 0;
      0, 0, 0, 0, 4, -5, 0, 0;
      0, 0, 0, 0, 0, 3, -4, 0;
      0, 0, 0, 0, 0, 0, 2, -3;
      0, 0, 0, 0, 0, 0, 0, 1]) (d := ![60, 60, 60, 60, 60, 60, 60, 60]) (w := ![30, 30, 10, 2, 3, 5, 10, 30])
  decide +kernel


theorem finite_cartan (τ : Tag) : (τ.cartanᵀ).IsFiniteCartan := by
  cases τ
  · exact finite_G2
  · exact finite_F4
  · exact finite_D4
  · exact finite_E6
  · exact finite_E7
  · exact finite_E8

abbrev Lattice (τ : Tag) := Fin τ.rank → ℤ

def model (τ : Tag) : CartanMatrix.Realisation (Fin τ.rank) ℤ (Lattice τ) (Lattice τ) where
  sRoot i := Pi.single i 1
  sCoroot j := τ.cartan j
  matrix := τ.cartanᵀ
  isCartan := finite_cartan τ
  pairing := dotProductEquiv ℤ (Fin τ.rank)
  isPerfPair := LinearEquiv.instIsPerfPair _
  pairingMatrix i j := by simp

abbrev Roots (τ : Tag) := (model τ).idx
abbrev datum (τ : Tag) := (model τ).toRootPairing
abbrev base (τ : Tag) := Cartan.base (model τ)
abbrev node (τ : Tag) := Cartan.indices (model τ)

instance (τ : Tag) : Fintype (Roots τ) := Fintype.ofFinite _

theorem cartan_node (τ : Tag) (i j : Fin τ.rank) :
    (base τ).cartanMatrix (node τ i) (node τ j) = τ.cartan j i :=
  Cartan.cartan (model τ) i j

theorem realised (τ : Tag) : Geck.HasCartan (base τ) τ.cartanᵀ :=
  ⟨node τ, cartan_node τ⟩

private theorem recognise (τ : Tag) (M : Matrix (Fin τ.rank) (Fin τ.rank) ℤ)
    (h : ((List.finRange τ.rank).all fun i => (List.finRange τ.rank).all fun j =>
      decide (M i j = τ.cartan j i)) = true) : Geck.HasCartan (base τ) M := by
  simp only [List.all_eq_true, List.mem_finRange, forall_const, decide_eq_true_eq] at h
  exact ⟨node τ, fun i j => (cartan_node τ i j).trans (h i j).symm⟩

theorem split (τ : Tag) (h : τ ≠ .D4) : Geck.SplitType (base τ) := by
  cases τ
  · exact Or.inl (recognise .G2 CartanMatrix.G₂ (by decide +kernel))
  · exact Or.inr (Or.inl (recognise .F4 CartanMatrix.F₄ (by decide +kernel)))
  · exact (h rfl).elim
  · exact Or.inr (Or.inr (Or.inl (recognise .E6 (CartanMatrix.E 6) (by decide +kernel))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (recognise .E7 (CartanMatrix.E 7) (by decide +kernel)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (recognise .E8 (CartanMatrix.E 8) (by decide +kernel)))))

theorem twisted (t : TwistTag) : Geck.TwistedType (base t.tag) t.order := by
  cases t
  · exact Or.inr ⟨(recognise .E6 (CartanMatrix.E 6) (by decide +kernel)), rfl⟩
  · refine Or.inl ⟨?_, rfl⟩
    let π : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    have he : ∀ i j : Fin 4, Tag.D4.cartan (π j) (π i) = CartanMatrix.D 4 i j := by
      intro i j
      unfold π
      fin_cases i <;> fin_cases j <;> decide +kernel
    exact ⟨π.trans (node .D4), fun i j => (cartan_node .D4 (π i) (π j)).trans (he i j)⟩

end GI.Simple.GeckBridge
end
