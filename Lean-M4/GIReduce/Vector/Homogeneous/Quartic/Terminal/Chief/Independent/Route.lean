import GITheory.FPT.Classification
import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Independent.Basis
import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Independent.Ambient

/-!
# The active representatives define exactly the route of the numbered model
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

set_option maxHeartbeats 78000 in
theorem route_same :
    C.independentRoute main r w =
      modelRoute (π := C.activePerm) (C.refined N.powerBase.K) C.indexedLines C.label_cap
        (C.indexedOrder r) (C.localFactor main) C.activeRows C.activeRows_spec.full
        (C.activeRepresentative main) w := by
  unfold independentRoute modelRoute
  rfl

end GI.Vector.Affine.Frame.Chief
