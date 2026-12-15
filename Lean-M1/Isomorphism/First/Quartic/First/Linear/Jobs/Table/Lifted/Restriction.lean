import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Slices
import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Marks
import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Clusters.Program

/-!
# The listed restriction on one orbit

The active mask contains every copy of every mark. The listed
policy uses internal order width, while its external width field
is zero. The detector follows by pulling the kernel identity back
along the projection to the true image.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted.Cover

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open GI.Quartic.TableRAM.Primitive
open Labelled.Subsets (Place Permit RunsAt)
open GI.Vector.Homogeneous.Terminal


namespace Board

variable (b : Board) (hk : b.z.kernel ≤ b.τ.toPerm.ker)

include hk in
theorem detect : b.z.rho.toPerm.ker ≤ b.τ.toPerm.ker :=
  (Row.Upper.kernel b.z.D b.z.y.hd b.z.y.z).le.trans hk

def restriction (i : Fin b.n) : Label.Restriction b.τ i b.z.layer Finset.univ
    b.z.k (Fixed.Quartic.width b.z.y.d) where
  mode := .standard (Row.Upper.policy b.z.D b.z.y.hd b.z.y.z)
  positive := Label.Orbit.active (Row.Upper.positive b.z.y.hd b.z.y.z)
  stable := Label.preserves_of_act (fun _ _ _ _ => Finset.mem_univ _)
  detect := by
    have h := (Label.domain_univ b.z.rho (Label.Orbit.kernel b.τ i _ (b.detect hk))).lower
    rw [top_inf_eq] at h
    exact h

def problem (i : Fin b.n) : Labelled.Problem where
  x := b.z.x
  hd := b.z.hd
  H := b.z.H
  S := b.z.S
  n := (b.z.tags + 1) * b.z.M.n
  m := b.z.M.m
  k := b.n
  u := Fixed.Quartic.width b.z.y.d
  ρ := b.z.rho
  σ := b.z.sigma
  τ := b.τ
  P := b.z.layer
  i := i
  A := Finset.univ
  z := b.restriction hk i
  c := b.c
  B := b.z.y.cap
  area := b.z.y.area
  small := b.small

def solve (i : Fin b.n) : b.z.place.Cmd :=
  Label.Orbit.transitive b.z.S b.z.rate b.z.t b.z.hd b.τ i
    (Row.Upper.positive b.z.y.hd b.z.y.z)
    (Row.Upper.policy b.z.D b.z.y.hd b.z.y.z) (b.detect hk) b.c

theorem worker (i : Fin b.n) : b.solve hk i = (b.problem hk i).worker := by rfl

def one : Fin b.n → b.z.place.Cmd :=
  Label.Orbit.one b.z.S b.z.rate b.z.t b.z.hd b.τ
    (Row.Upper.positive b.z.y.hd b.z.y.z)
    (Row.Upper.policy b.z.D b.z.y.hd b.z.y.z) (b.detect hk) b.c

theorem descend (i : Fin b.n) : b.one hk i = (b.slice i).solve
    (hk.trans (Label.Orbit.kernel_roster b.τ _)) (Label.Orbit.first b.z.S b.τ i) := rfl

end Board


end GI.Quartic.TableRAM.Lifted.Cover
