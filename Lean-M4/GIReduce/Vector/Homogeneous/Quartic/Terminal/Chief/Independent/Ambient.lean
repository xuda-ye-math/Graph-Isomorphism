import GITheory.FPT.Classification
import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Independent.Letter
import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Moving.Raw
import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Moving.Representative

/-!
# The product and route used at a displayed row

The row order is the actual order of the active slots. The source of an
output is obtained from the outer permutation. At this source we read
the component indexed by the orbit representative of the output.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Coordinates.Independent

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0,0} p P d} (C : N.Chief) [DecidableEq P]
    [Nontrivial N.V] (main : GI.CFSG.Factors) (r : Fin C.lineRows.length)

open SlotOrbit.Full

abbrev independentFactors (j : (C.rawOrbit r).Rep) :=
  (C.localFactor main ((C.rawOrbit r).embed j)).H

abbrev independentGroups := LocalProduct.groups (C.independentFactors main r)

abbrev AmbientAt {S H K : Type} [Group H] [Group K] [Fintype S] [DecidableEq S]
    {π : H →* Equiv.Perm S} (O : SlotOrbit π) (B : O.Rep → Subgroup K) : Type :=
  (layout O B).ambient

abbrev independentAmbient : Type :=
  AmbientAt (C.rawOrbit r) (C.independentGroups main r)

abbrev independentRead (j : (C.rawOrbit r).Rep) (a : C.independentGroups main r j) :=
  C.activeRepresentative main ((C.rawOrbit r).embed j)
    ((LocalProduct.iso (C.independentFactors main r) j).symm a)

variable (w : C.independentAmbient main r)

def independentRoute : Route C.activePerm :=
  route (π := C.activePerm) (H := C.rawStabilizer r)
    (C.rawOrbit r) (C.independentGroups main r) w (C.independentRead main r)

theorem independent_source (x : C.activeSlots) :
    w.val.outer (.inl x) = .inl ((C.independentRoute main r w).source x) :=
  row_outer (C.rawOrbit r) (C.independentGroups main r) w x

theorem independent_letter (x : C.activeSlots) :
    let O := C.rawOrbit r
    let y := (C.independentRoute main r w).source x
    let j := O.kind x
    (C.independentRoute main r w).letter x =
      (O.transport y).val⁻¹ *
        (C.activeRepresentative main (O.embed j) (w.val.base (.inl y) j)).val *
          (O.transport x).val := rfl

end GI.Vector.Affine.Frame.Chief

