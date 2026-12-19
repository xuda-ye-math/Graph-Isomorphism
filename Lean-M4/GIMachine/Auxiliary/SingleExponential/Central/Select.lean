import GIMachine.Auxiliary.SingleExponential.Central.Axes

/-!
# Numbering a subset of displayed labels

Retain the original order. This construction applies both to orbit
representatives and to the members of any one orbit.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Position.Batches
open Elimination Module ExtensionRows Central

namespace Axes

variable {I : Type} (a : Axes I) (p : I → Prop) [DecidablePred p]

def retained := (List.finRange a.size).filter fun i => decide (p (a.atIndex i))

theorem member (i : Fin a.size) : i ∈ a.retained p ↔ p (a.atIndex i) := by
  simp [retained]

def point (j : Fin (a.retained p).length) : {i // p i} :=
  ⟨a.atIndex ((a.retained p).get j),(a.member p _).mp (List.get_mem _ _)⟩

theorem point_bijective : Function.Bijective (a.point p) := by
  constructor
  · intro u v e
    have h : (a.retained p).Nodup := (List.nodup_finRange _).filter _
    exact List.nodup_iff_injective_get.mp h (a.number.symm.injective (congrArg Subtype.val e))
  intro i
  have h : a.number i.val ∈ a.retained p := (a.member p _).mpr (by
    rw [atIndex,Equiv.symm_apply_apply]
    exact i.property)
  obtain ⟨j,hj⟩ := List.get_of_mem h
  refine ⟨j,Subtype.ext ?_⟩
  exact (congrArg a.atIndex hj).trans (Equiv.symm_apply_apply _ _)

abbrev select : Axes {i // p i} :=
  ⟨(a.retained p).length,(Equiv.ofBijective _ (a.point_bijective p)).symm⟩

theorem select_at (j : {i // p i}) :
    (a.retained p).get ((a.select p).number j) = a.number j.val := by
  apply a.number.symm.injective
  exact (congrArg Subtype.val ((a.select p).number.symm_apply_apply j)).trans
    (a.number.symm_apply_apply _).symm

end Axes
end GI.RAM.Auxiliary.SingleExponential.Lifts
