import GITheory.Group.Classification.Bridge.Classical.Coverage
import CFSG.Milestones.FAM_classical_model_membership

/-!
# Classical groups in the classification catalogue

The six admissible tags recover the matrix witnesses in `coverage`.
The catalogue's matrix elaborator expands the same isometry equations,
and both projective quotients use the ambient scalar subgroup.
-/

namespace GI.Simple.ClassicalBridge

/-- Transfer a classical catalogue witness to the local family. The
simplicity and perfectness hypotheses concern only the target group. -/
theorem of_classicalRep {T : Type} [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
    (h : _root_.CFSG.Milestones.ClassicalRep T) : ClassicalFamily T := by
  obtain ⟨t,n,p,f,⟨hp,hf,ha⟩,hm⟩ := h
  apply coverage (n := n) hp hf
  cases t with
  | PSL => exact Or.inl ⟨ha,hm⟩
  | PSU => exact Or.inr (Or.inl ⟨ha,hm⟩)
  | PSp => exact Or.inr (Or.inr (Or.inl ⟨ha,hm⟩))
  | POmegaOdd => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha,hm⟩)))
  | POmegaPlus => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha,hm⟩))))
  | POmegaMinus => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha,hm⟩))))
  | _ => exact hm.elim

end GI.Simple.ClassicalBridge
