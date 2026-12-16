import GITheory.Group.Height.Outer.PSL.Solvable

/-!
# Independent audit of the projective linear family

Test the representative formula and the outer group in their concrete
actions. The final two checks transport the result along any chosen
isomorphism, including in dimension two.
-/

namespace GI.Verify.PSLOuter

open GI.Height.OuterBudget.Projective
open scoped MatrixGroups commutatorElement

variable {n : ℕ} {F : Type*} [Field F] [Finite F]

theorem representatives (e : MulAut PSL(n+3,F)) :
    ∃ (g : GL (Fin (n+3)) F) (σ : F ≃+* F) (d : Fin (n+3) → Fˣ)
      (a : MulAut PSL(n+3,F)), (a = e ∨ a = e * graph) ∧
      ∀ (i j : Fin (n+3)) (hij : i ≠ j) (x : F),
        glConj g (a (root hij x)) = root hij (σ x * (d i : F) / (d j : F)) := by
  obtain ⟨g,hg⟩ := normalize e
  have ha : ∃ a, (a = e ∨ a = e * graph) ∧ Preserves (glConj g * a) := by
    rcases hg with h|h
    · exact ⟨e,Or.inl rfl,h⟩
    exact ⟨e * graph,Or.inr rfl,by rwa [← mul_assoc]⟩
  obtain ⟨a,hea,h⟩ := ha
  let b : stabilizer n F := ⟨glConj g * a,h⟩
  refine ⟨g,normalized b,weights b,a,hea,fun i j hij x => ?_⟩
  exact (on_root b hij x).trans (congrArg (root hij) (diagonal_field b hij x))

local instance {T : Type*} [Group T] : (MulAut.conj (G := T)).range.Normal :=
  GI.Simple.inner_normal T

theorem commute_commutators (x y z w : MulAut PSL(n+3,F) ⧸
    (MulAut.conj (G := PSL(n+3,F))).range) : ⁅⁅x,y⁆,⁅z,w⁆⁆ = 1 :=
  commutatorElement_eq_one_iff_mul_comm.mpr
    (scalarImage_commute (outer_commutator x y) (outer_commutator z w))

theorem transported {T : Type*} [Group T] (e : PSL(n+2,F) ≃* T) :
    Subgroup.derivedSeries (MulAut T ⧸ (MulAut.conj (G := T)).range) 2 = ⊥ :=
  GI.Simple.ProjectiveLinear.outer_derived ⟨n,F,inferInstance,inferInstance,⟨e⟩⟩

theorem local_height {T : Type} [Group T] [Finite T] (e : PSL(n+2,F) ≃* T)
    (D : Subgroup (MulAut T ⧸ (MulAut.conj (G := T)).range)) :
    GI.Height.height D ≤ 2 :=
  GI.Height.height.le_iff.mpr (GI.Height.At.derived_subgroup (transported e) D)

#print axioms representatives
#print axioms commute_commutators
#print axioms transported
#print axioms local_height
#print axioms GI.Simple.ProjectiveLinear.outer_solvable
#print axioms GI.Height.OuterBudget.Low.of_projective
#print axioms GI.Height.OuterBudget.Estimates.of_non_projective

end GI.Verify.PSLOuter
