import GITheory.FPT.Classification
import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Independent.SolutionProjection

/-!
# The prime-field system and the wreath action at a genuine row
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Coordinates.Independent

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0,0} p P d} (C : N.Chief) [DecidableEq P]
    [Nontrivial N.V] (main : GI.CFSG.Factors) (r : Fin C.lineRows.length)

open SlotOrbit.Full
attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable (w : C.independentAmbient main r)

example :
    ∃ T : End (ZMod p) N.V, T ≠ 0 ∧
      ∀ b ∈ C.independentPairs (C.independentRoute main r w), T * b.1 = b.2 * T := by
  obtain ⟨T,hn,h⟩ := C.independent_nonzero (C.independentRoute main r w)
  exact ⟨T,hn,(C.independentEquations_iff _ _).mp h⟩

example (T : End (ZMod p) N.V) (hn : T ≠ 0)
    (hs : ∀ b ∈ C.independentPairs (C.independentRoute main r w), T * b.1 = b.2 * T) :
    ∃ A : N.V ≃ₗ[N.powerBase.K] N.V, (∀ v, A v = T v) ∧
      ∃ c : N.powerBase.Kˣ, ∀ z : N.Fourth,
        C.indexedFamily.q (C.solverLabel r) (N.fourthExtension (fourth N.powerBase.K A z)) =
        (c : N.powerBase.K) • (C.localBasisModel main r).onWreath w
          (C.indexedFamily.q (C.solverLabel r) (N.fourthExtension z)) := by
  have h := (C.independentEquations_iff _ _).mpr hs
  exact ⟨h.equiv hn,h.equiv_apply hn,C.independent_solution_projection main r w T h hn⟩

#print axioms independent_source
#print axioms independent_letter
#print axioms independentEquations_iff
#print axioms independent_nonzero
#print axioms independentEquations.equiv_apply
#print axioms independent_solution_projection

end GI.Vector.Affine.Frame.Chief
