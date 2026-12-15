import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Action.Motion

/-!
# Matrix action and conjugation audit
-/

namespace GI.Verify.SlotAction

open GI.Vector.Affine.Frame GI.FiniteAlgebra Module TensorProduct

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {K : N.NormalNode} {B : N.Packing K a R}
    {z : Selection B} {E : Type} [Field E] [Algebra N.powerBase.K E]

theorem realization (S : z.Presentation E) (he : IsField (N.action.intertwiners ⊤)) :
    ∃ A : S.Actions,
      (∀ i u, S.f i ((A i).linear.act u) =
        (FourthPower.change E N.powerBase.representation).act u.val) ∧
      (∀ i (W : Submodule E (S.V i)), (∀ g, ∀ v ∈ W, (A i).projective.act g v ∈ W) →
        W = ⊥ ∨ W = ⊤) ∧
      (∀ i t, (∃ c : Eˣ, ∀ x, (A i).projective.act t x = (c : E) • x) → t = 1) ∧
      ∀ g i t, ∃ c : Eˣ, ∀ x,
        S.lift g i ((A (z.π g i)).projective.act (z.factorEquiv g i t) x) =
          (c : E) • (A i).projective.act t (S.lift g i x) := by
  obtain ⟨A⟩ := S.actions_nonempty he
  exact ⟨A, fun i => (A i).exact, fun i => (A i).simple,
    fun i => (A i).faithful, S.projective_motion A⟩

#print axioms SelectedSlot.linear_exists
#print axioms SelectedSlot.linear_simple
#print axioms SelectedSlot.scalar_iff
#print axioms SelectedSlot.descend
#print axioms SelectedSlot.action_nonempty
#print axioms Selection.Presentation.linear_motion
#print axioms Selection.Presentation.alternating_motion
#print axioms realization

end GI.Verify.SlotAction
