import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Independent.Decode
import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Independent.Fixed

/-!
# One original group element for every output position

An input slot moves to its orbit representative, then the local
implementer acts, and the final transporter lands at the output slot.
The middle element only needs to stabilize the representative. It need
not stabilize the chosen label of the full fourth tensor power.
-/

noncomputable section

namespace GI.Vector.Coordinates.SlotOrbit.Full

open Equiv Module GI.FiniteAlgebra GI.Vector.Source.Atoms GI.Position.Batches.Mixed
open scoped TensorProduct

variable {S G K : Type} [Group G] [Group K] [Fintype S] [DecidableEq S]
    {π : G →* Perm S} {H : Subgroup G} (O : SlotOrbit (π.comp H.subtype))
    (B : O.Rep → Subgroup K) (w : (layout O B).ambient)
    (read : ∀ j, B j → Fix π (O.embed j))

def letter (x : S) : G :=
  (O.transport (rowPerm O B w x)).val⁻¹ *
    (read (O.kind x) (value O B w x)).val * (O.transport x).val

theorem letter_rep (x : S) :
    (O.transport (rowPerm O B w x)).val * letter O B w read x =
      (read (O.kind x) (value O B w x)).val * (O.transport x).val := by
  rw [letter,← mul_assoc,mul_inv_cancel_left]

theorem letter_source (x : S) :
    π (letter O B w read x) x = rowPerm O B w x := by
  apply (π (O.transport (rowPerm O B w x)).val).injective
  rw [← Perm.mul_apply,← map_mul,letter_rep,map_mul,Perm.mul_apply]
  have h (x : S) : π (O.transport x).val x = O.embed (O.kind x) := O.kind_target x
  rw [h,h,row_kind]
  exact (mem_fix π _ _).mp (read _ _).property

def route : Independent.Route π where
  source := rowPerm O B w
  letter := letter O B w read
  place := letter_source O B w read

end GI.Vector.Coordinates.SlotOrbit.Full

