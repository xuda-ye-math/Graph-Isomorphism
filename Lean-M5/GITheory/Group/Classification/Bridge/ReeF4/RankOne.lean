import GITheory.Group.Classification.Bridge.ReeF4.Gaussian
import GITheory.Group.Classification.Bridge.Geck.Group

/-!
# Rank-one homomorphisms for the adjoint model

Transport the two elementary transvection laws along the coordinate
equivalence. These laws determine the range and detect nontriviality.
-/

noncomputable section
namespace GI.Simple.GeckBridge

open _root_.CFSG.Blueprint.Chevalley
open Matrix
open Geck
open scoped MatrixGroups Classical

variable (τ : Tag) (K : Type) [Field K] (i : Fin τ.rank)

def rankOne : SL(2,K) →* ModGL τ K :=
  (ambient τ K).symm.toMonoidHom.comp (Bruhat.exists_rank_one (node τ i) K).choose

theorem rankOne_x (a : K) :
    (rankOne τ K i (SpecialLinearGroup.transvection (show (0 : Fin 2) ≠ 1 by decide) a)).val =
      xOp τ K i a := by
  apply (ambient_x _ _ _).mp
  rw [rankOne, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
  exact (Bruhat.exists_rank_one (node τ i) K).choose_spec.1 a

theorem rankOne_y (a : K) :
    (rankOne τ K i (SpecialLinearGroup.transvection (show (1 : Fin 2) ≠ 0 by decide) a)).val =
      yOp τ K i a := by
  apply (ambient_y _ _ _).mp
  rw [rankOne, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
  exact (Bruhat.exists_rank_one (node τ i) K).choose_spec.2 a

theorem upper_lower_induction {K : Type} [Field K] (P : SL(2,K) → Prop)
    (hx : ∀ a : K, P (SpecialLinearGroup.transvection (show (0 : Fin 2) ≠ 1 by decide) a))
    (hy : ∀ a : K, P (SpecialLinearGroup.transvection (show (1 : Fin 2) ≠ 0 by decide) a))
    (hm : ∀ x y, P x → P y → P (x * y)) (g : SL(2,K)) : P g := by
  apply SL2.transvection_induction P _ hm g
  intro j k hjk a
  fin_cases j <;> fin_cases k
  · exact (hjk rfl).elim
  · exact hx a
  · exact hy a
  · exact (hjk rfl).elim

theorem rankOne_mem (g : SL(2,K)) : rankOne τ K i g ∈ adjointGroup τ K := by
  apply upper_lower_induction (fun z => rankOne τ K i z ∈ adjointGroup τ K) _ _ _ g
  · exact fun a => Subgroup.subset_closure ⟨i, a, Or.inl (rankOne_x τ K i a)⟩
  · exact fun a => Subgroup.subset_closure ⟨i, a, Or.inr (rankOne_y τ K i a)⟩
  · intro x y hx hy
    rw [map_mul]
    exact Subgroup.mul_mem _ hx hy

private theorem positive_ne_one {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} [Fintype ι] [P.IsReduced] {b : P.Base} (j : b.support) :
    positive j (1 : K) ≠ 1 := by
  intro h
  let x : Index b → K := Sum.elim (fun _ => 0) (fun _ => 1)
  have hx := positive_left (i := j) (1 : K) x j
  rw [h] at hx
  change (0 : K) = _ at hx
  simp [x] at hx

theorem rankOne_ne_one : rankOne τ K i ≠ 1 := by
  intro h
  have hx := (ambient_x _ _ _).mpr (rankOne_x τ K i 1)
  rw [h, MonoidHom.one_apply, map_one] at hx
  exact positive_ne_one K (node τ i) hx.symm

end GI.Simple.GeckBridge
end
