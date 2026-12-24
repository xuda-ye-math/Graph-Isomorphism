import GITheory.Group.Classification.Bridge.ReeF4.RankOne
import CFSG.Blueprint.Catalog

/-!
# Paired rank-one maps in the Ree relation

The relation contains each pair on elementary generators. Its closure
therefore contains the whole image of SL₂. For the reverse order the
two powers of Frobenius add up to the field degree.
-/

noncomputable section
namespace GI.Simple.GeckBridge

open _root_.CFSG.Blueprint.Chevalley
open Matrix
open Geck
open scoped MatrixGroups Classical

open _root_.CFSG.Blueprint

private theorem map_transvection {K : Type} [Field K] (φ : K →+* K)
    {i j : Fin 2} (h : i ≠ j) (c : K) :
    SpecialLinearGroup.map φ (SpecialLinearGroup.transvection h c) =
      SpecialLinearGroup.transvection h (φ c) := by
  apply Subtype.ext
  change φ.mapMatrix (1 + Matrix.single i j c) = 1 + Matrix.single i j (φ c)
  rw [map_add, map_one]
  exact congrArg (fun A : Matrix (Fin 2) (Fin 2) K => 1 + A) (Matrix.map_single i j c φ)

theorem rankOne_relation {τ : Tag} (K : Type) [Field K] (p a : ℕ) [ExpChar K p]
    (σ : Equiv.Perm (Fin τ.rank)) (e : Fin τ.rank → ℕ) (i j : Fin τ.rank)
    (hs : σ i = j) (he : e i = p ^ a) (g : SL(2,K)) :
    (rankOne τ K i g, (rankOne τ K j).comp (SpecialLinearGroup.map (iterateFrobenius K p a)) g) ∈
      reeRelationGroup τ K σ e := by
  apply upper_lower_induction (fun u =>
    (rankOne τ K i).prod ((rankOne τ K j).comp (SpecialLinearGroup.map (iterateFrobenius K p a))) u ∈
      reeRelationGroup τ K σ e) _ _ _ g
  · intro c
    rw [MonoidHom.prod_apply, MonoidHom.comp_apply, map_transvection]
    refine Subgroup.subset_closure ⟨i, c, Or.inl ⟨rankOne_x τ K i c, ?_⟩⟩
    rw [hs, he]
    exact rankOne_x τ K j (c ^ p ^ a)
  · intro c
    rw [MonoidHom.prod_apply, MonoidHom.comp_apply, map_transvection]
    refine Subgroup.subset_closure ⟨i, c, Or.inr ⟨rankOne_y τ K i c, ?_⟩⟩
    rw [hs, he]
    exact rankOne_y τ K j (c ^ p ^ a)
  · intro x y hx hy
    rw [map_mul]
    exact (reeRelationGroup τ K σ e).mul_mem hx hy

theorem rankOne_relation_swap {τ : Tag} (K : Type) [Field K] [Finite K]
    (p a b : ℕ) [ExpChar K p] (σ : Equiv.Perm (Fin τ.rank)) (e : Fin τ.rank → ℕ)
    (i j : Fin τ.rank) (hs : σ j = i) (he : e j = p ^ b) (hK : Nat.card K = p ^ (a+b))
    (g : SL(2,K)) :
    ((rankOne τ K j).comp (SpecialLinearGroup.map (iterateFrobenius K p a)) g,
      rankOne τ K i g) ∈ reeRelationGroup τ K σ e := by
  let := Fintype.ofFinite K
  have hm : SpecialLinearGroup.map (iterateFrobenius K p b)
      (SpecialLinearGroup.map (iterateFrobenius K p a) g) = g := by
    ext u v
    change (g u v ^ p ^ a) ^ p ^ b = g u v
    rw [← pow_mul, ← pow_add, ← hK, Nat.card_eq_fintype_card, FiniteField.pow_card]
  have h := rankOne_relation K p b σ e j i hs he
    (SpecialLinearGroup.map (iterateFrobenius K p a) g)
  rw [MonoidHom.comp_apply, hm] at h
  exact h

end GI.Simple.GeckBridge
end
