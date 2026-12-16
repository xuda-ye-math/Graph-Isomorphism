import GITheory.Group.Height.Outer.PSU.Base.RankOne

/-!
# Action of the unitary plane on the fixed-field line

Apply the skew basis to a column over the fixed field. The plane
isomorphism intertwines this embedding with the usual column action of
SL₂. The Hermitian norm becomes an alternating determinant with one
conjugated column.
-/

namespace GI.Height.OuterBudget.Unitary.RankOne

open Matrix GI.Hermitian GI.ClassicalGroup
open scoped MatrixGroups

variable {F : Type*} [Field F] [StarRing F] {a z : F}

def entries (x : Fin 2 → fixed F) : Fin 2 → F := fun i => x i

def vector (a z : F) (x : Fin 2 → fixed F) : Fin 2 → F :=
  plane a z *ᵥ entries x

theorem vector_smul (a z : F) (c : fixed F) (x : Fin 2 → fixed F) :
    vector a z (c • x) = (c : F) • vector a z x :=
  mulVec_smul (plane a z) (c : F) (entries x)

theorem entries_action (g : SL(2,fixed F)) (x : Fin 2 → fixed F) :
    entries (g • x) = (extend F g).val *ᵥ entries x :=
  funext ((fixed F).subtype.map_mulVec g.val x)

variable (hz : star z ≠ z) (ha : star a * a = -1)

theorem vector_action (g : SL(2,fixed F)) (x : Fin 2 → fixed F) :
    (equiv hz ha g).val *ᵥ vector a z x = vector a z (g • x) := by
  rw [vector,vector,mulVec_mulVec,equiv_intertwine,entries_action,mulVec_mulVec]

include hz ha

theorem plane_bijective : Function.Bijective (plane a z).mulVec :=
  ⟨mulVec_injective_of_isUnit (basis hz ha).isUnit,
    mulVec_surjective_iff_isUnit.mpr (basis hz ha).isUnit⟩

theorem vector_injective : Function.Injective (vector a z) := by
  intro x y h
  have he : entries x = entries y := (plane_bijective hz ha).1 h
  exact funext fun i => Subtype.ext (congrFun he i)

theorem pairing_plane (v w : Fin 2 → F) :
    pairing starRingAut (plane a z *ᵥ v) (plane a z *ᵥ w) =
      (z - star z) * (star (v 0) * w 1 - star (v 1) * w 0) := by
  have hw : (starRingAut ∘ (plane a z *ᵥ v)) =
      (plane a z).map starRingAut *ᵥ (starRingAut ∘ v) :=
    funext ((starRingEnd F).map_mulVec _ _)
  have h : pairing starRingAut (plane a z *ᵥ v) (plane a z *ᵥ w) =
      (starRingAut ∘ v) ⬝ᵥ ((star (plane a z) * plane a z) *ᵥ w) := by
    rw [pairing,hw,dotProduct_mulVec,vecMul_mulVec,dotProduct_mulVec]
    rfl
  rw [h,show star (plane a z) * plane a z = gram z from basis_gram hz ha]
  simp [gram,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  ring

theorem vector_isotropic (x : Fin 2 → fixed F) :
    pairing starRingAut (vector a z x) (vector a z x) = 0 := by
  rw [vector,pairing_plane hz ha]
  simp only [entries,fixed_star]
  ring

end GI.Height.OuterBudget.Unitary.RankOne
