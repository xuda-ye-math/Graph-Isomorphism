import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Moving.Raw
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Evaluation.Input
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Order.Rosters
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Generators

/-!
# The prime-field evaluation cell at one installed label

The local lists enumerate the quotient groups once each. The slot
product preserves this property. Neither enumeration changes when we
choose the projected columns as a basis at the current label.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Module GI.Vector.Coordinates GI.Vector.Affine GI.Vector.Affine.Frame.Coordinate
open GI.FiniteAlgebra GI.Bound.CurrentTop GI.Vector.Affine.Frame
open Join.Quartic Mixed.EvaluationRAM

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

def Distinct {p d ℓ : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : Chart N} {i : Fin C.count}
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {A : C.Action i F V} (D : A.LocalModel ℓ) : Prop :=
  ∀ j, (D.formal.localList j).Nodup

def ofModel {p d ℓ k : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {C : Chart N} {i : Fin C.count}
    {F V : Type} [Field F] [Algebra (ZMod p) F] [AddCommGroup V] [Module F V]
    {A : C.Action i F V} (D : A.LocalModel ℓ)
    (e : Basis (Fin k) (ZMod p) F) (h : 0 < ℓ)
    (u : ∀ j, (D.formal.localList j).Nodup) (y : N.VectorPair) : Cell where
  p := p
  d := d
  ℓ := ℓ
  k := k
  P := P
  N := N
  C := C
  i := i
  F := F
  V := V
  X := D.X
  G := D.G
  ι := D.colors
  Y := D.layout
  A := A
  D := D.formal
  e := e
  positive := h
  distinct := u
  source := A.π y.source
  target := A.π y.target

namespace Point

variable {d : ℕ} (z : Point d) [Nontrivial z.M.V] (r : Fin z.C.lineRows.length)

theorem uniqueFactor (j : z.C.activeSlots) : (z.C.localFactor z.main j).roster.Nodup := by
  let := z.C.fieldEquality
  let M := Join.moving (π := z.C.activePerm) (z.C.refined z.M.powerBase.K)
  let b := (z.C.basedData z.C.activeRows z.C.activeRows_spec).linear j
  exact Mixed.Order.local_roster (ProjectiveImage.image (M.slotAction j)) _
    (ProjectiveImage.test_eq (M.slotAction j) b)
    (M.slotGens j z.M.gens z.M.generated) _

abbrev slotScan := z.C.rawOrbit r

theorem unique :
    Distinct (z.C.localBasisModel z.main r) := by
  let := z.C.fieldEquality
  let O := z.slotScan r
  let T := fun j : O.Rep => z.C.localFactor z.main (O.embed j)
  intro j
  change z.C.activeSlots ⊕ _ at j
  cases j with
  | inl x => exact List.nodup_dedup (LocalProduct.localList (fun j => (T j).H)
      (fun j => (T j).roster) (O.kind x))
  | inr x => exact Empty.elim x.1.1

include z in
omit [Nontrivial z.M.V] in
theorem width_positive : 0 < 20282 * eta d :=
  Nat.mul_pos (by decide) ((by decide : 0 < 7).trans_le (Abelian.Realize.eta_seven z.hd))

def evalCell : Cell :=
  ofModel (z.C.localBasisModel z.main r) z.C.scalarBasis z.width_positive (z.unique r) z.y

end Point

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
