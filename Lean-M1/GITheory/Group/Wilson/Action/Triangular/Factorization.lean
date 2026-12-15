import GITheory.Group.Wilson.Action.Triangular.Torus
import GITheory.Group.Wilson.Action.Scale
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# The two triangular subgroups intersect in the split torus

Torus normalization of individual roots extends to either half of
the root cycle. The flags then give uniqueness of the product of
negative, positive and torus elements independently of Bruhat laws.
-/

namespace GI.Wilson

open Subgroup

variable {F : Type*} [Field F] [CharP F 2] {τ : F ≃+* F} (hτ : Twist τ)

theorem H_normalizes_positive :
    H τ ≤ normalizer (positive hτ : Set (group τ)) := by
  unfold positive
  refine le_trans ?_ (iInf_normalizer_le_normalizer_iSup _)
  refine le_iInf fun i => le_trans ?_ (iInf_normalizer_le_normalizer_iSup _)
  exact le_iInf fun _ => H_normalizes_X hτ i

theorem H_normalizes_negative :
    H τ ≤ normalizer (negative hτ : Set (group τ)) := by
  unfold negative
  refine le_trans ?_ (iInf_normalizer_le_normalizer_iSup _)
  refine le_iInf fun i => le_trans ?_ (iInf_normalizer_le_normalizer_iSup _)
  exact le_iInf fun _ => H_normalizes_X hτ i

theorem positive_sup_H_inf_negative_sup_H :
    (positive hτ ⊔ H τ) ⊓ (negative hτ ⊔ H τ) = H τ := by
  refine le_antisymm ?_ (le_inf le_sup_right le_sup_right)
  rintro g ⟨hp,hn⟩
  change g ∈ ((positive hτ ⊔ H τ : Subgroup (group τ)) : Set (group τ)) at hp
  rw [coe_mul_of_right_le_normalizer_left _ _ (H_normalizes_positive hτ)] at hp
  obtain ⟨u,hu,t,ht,rfl⟩ := hp
  have hm : u ∈ negative hτ ⊔ H τ := by
    have he := (negative hτ ⊔ H τ).mul_mem hn (mem_sup_right ((H τ).inv_mem ht))
    rwa [mul_inv_cancel_right] at he
  change u*t ∈ H τ
  rw [disjoint_def.mp (positive_disjoint_negative_sup_H hτ) hu hm,one_mul]
  exact ht

theorem triangular_injective :
    Function.Injective (fun p : negative hτ × positive hτ × H τ =>
      p.1.val * (p.2.1.val * p.2.2.val)) := by
  let f : positive hτ × H τ → (positive hτ ⊔ H τ : Subgroup (group τ)) :=
    fun p => ⟨p.1.val * p.2.val,(positive hτ ⊔ H τ).mul_mem
      (mem_sup_left p.1.property) (mem_sup_right p.2.property)⟩
  intro a b he
  have hd := mul_injective_of_disjoint (negative_disjoint_positive_sup_H hτ)
    (a₁ := (a.1,f a.2)) (a₂ := (b.1,f b.2)) he
  obtain ⟨h₁,h₂⟩ := Prod.ext_iff.mp hd
  exact Prod.ext h₁ (mul_injective_of_disjoint (positive_disjoint_H hτ)
    (a₁ := a.2) (a₂ := b.2) (congrArg Subtype.val h₂))

end GI.Wilson
