import GITheory.FPT.Classification
import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Independent.Route
import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Independent.Form
import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Independent.Ambient
import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Independent.Solution
import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Columns.Model

/-!
# Independent wreath actions on the chosen label

The two fourth powers are compared in the ambient space before
projection. The selected model is precisely the one used for the
displayed row, including its quotient basis.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Coordinates.Independent

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0,0} p P d} (C : N.Chief) [DecidableEq P]
    [Nontrivial N.V] (main : GI.CFSG.Factors) (r : Fin C.lineRows.length)

open SlotOrbit.Full
open Join.Quartic

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable (w : C.independentAmbient main r)

theorem action_projected :
    Join.Quartic.RespectsProjection (C.independentLift (C.independentRoute main r w)) N.fourthExtension
      (C.indexedFamily.q (C.solverLabel r)) (C.localBasisModel main r).wreathProjective w :=
  project_native_map (π := C.activePerm) (C.refined N.powerBase.K)
    C.indexedLines C.label_cap (C.indexedOrder r) (C.localFactor main) C.activeRows
    C.activeRows_spec.full (C.activeRepresentative main) w (C.activeRepresentative_read main)
    C.activeRows_spec.nodup C.active_cap (C.independentRoute main r w) (C.route_same main r w)
    (C.columns (C.solverLabel r)).quotientBasis
    (TensorProduct.lid N.powerBase.K N.V).symm
    (C.independentLift (C.independentRoute main r w))
    (C.independentLift_extend (C.independentRoute main r w))

theorem independent_projection :
    ∃ c : N.powerBase.Kˣ, ∀ z : N.Fourth,
      C.indexedFamily.q (C.solverLabel r) (N.fourthExtension
        (fourth N.powerBase.K (C.independentLift (C.independentRoute main r w)) z)) =
      (c : N.powerBase.K) • (C.localBasisModel main r).onWreath w
        (C.indexedFamily.q (C.solverLabel r) (N.fourthExtension z)) :=
  C.action_projected main r w

end GI.Vector.Affine.Frame.Chief
