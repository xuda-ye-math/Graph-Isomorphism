import GITheory.Group.Height.Outer.PSL2.Abelian

/-!
# Independent check of the projective two-dimensional family

The ambient group needs no simplicity, cardinality or classification
hypotheses. Every field is finite and can have any characteristic.
-/

namespace GI.Verify.PSL2Outer

open GI.Height.OuterBudget.RankTwo
open scoped MatrixGroups

variable {F : Type*} [Field F] [Finite F]

theorem representatives (e : MulAut PSL(2,F)) :
    ∃ (x : PSL(2,F)) (a : F) (σ : F ≃+* F), a ≠ 0 ∧
      ∀ b : F, x * e (upper b) * x⁻¹ = upper (σ b * a) ∧
        x * e (lower b) * x⁻¹ = lower (σ b / a) := by
  obtain ⟨g,hg⟩ := normalize e
  let k : pair F := ⟨MulAut.conj g * e,hg⟩
  refine ⟨g,first k 1,normalized k,first_one_ne k,fun b => ?_⟩
  change k.val (upper b) = _ ∧ k.val (lower b) = _
  rw [on_upper,on_lower,first_normalized k b]
  refine ⟨rfl,congrArg lower ?_⟩
  apply (eq_div_iff (first_one_ne k)).mpr
  apply mul_right_cancel₀ (first_one_ne k)
  rw [← first_normalized,first_second k b]
  ring

local instance {T : Type*} [Group T] : (MulAut.conj (G := T)).range.Normal :=
  GI.Simple.inner_normal T

theorem abelian (F : Type*) [Field F] [Finite F]
    (x y : MulAut PSL(2,F) ⧸ (MulAut.conj (G := PSL(2,F))).range) :
    x * y = y * x :=
  isMulCommutative_iff.mp (outer_abelian F) x y

theorem transported {T : Type*} [Group T] (e : PSL(2,F) ≃* T) :
    Subgroup.derivedSeries (MulAut T ⧸ (MulAut.conj (G := T)).range) 1 = ⊥ :=
  derived e

theorem local_height {T : Type} [Group T] [Finite T] (e : PSL(2,F) ≃* T)
    (D : Subgroup (MulAut T ⧸ (MulAut.conj (G := T)).range)) :
    GI.Height.height D ≤ 1 :=
  GI.Height.height.le_iff.mpr (GI.Height.At.derived_subgroup (derived e) D)

#print axioms representatives
#print axioms abelian
#print axioms transported
#print axioms local_height
#print axioms GI.Height.OuterBudget.RankTwo.low

end GI.Verify.PSL2Outer
