import Isomorphism.LogSquared.RowLight

/-!
# Entry bounds for coprime images with no comparison oracle
-/

set_option autoImplicit false
namespace GI.LogSquared.Coordinates
open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)

open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
variable [Nontrivial N.V] [DecidableEq P] (c : CoverFacts) (main : GI.CFSG)

open GI.Vector.Source GI.Position.Batches
variable (a : (joined C c main).I)

variable [Fintype (Whole C c main (orbits C))] (f : PolarFacts)
namespace Nonmodular
open PreSource
variable {δ k : ℕ} (e : C.activeSlots → ℕ)
    (hd : ∏ i, e i ≤ δ) (hi : ∀ i, Simple.minIndex (C.movingType i) ≤ (e i ^ 2)^k)

set_option maxHeartbeats 900000 in
theorem solved_table (hp : ¬ p ∣ Nat.card N.action.left.range) (x : N.VectorPair) :
    let A := joined C c main
    let L := entries C c main e hd hi scalarCoefficient tracePower traceCoefficient_pos hp
      (reuse C c main e hd hi scalarCoefficient tracePower (suppliedTests C c main f e hd hi))
    MatchTable.entryWork A x L ≤
      (N.action.weight + N.dimension + δ + 3)^power k scalarCoefficient tracePower ∧
    ∀ z, (MatchTable.input A x L).Good (Fintype.card P) z →
      x.Good (Frame.Coordinate.finish C.simple x z) :=
  table C c main e hd hi scalarCoefficient tracePower traceCoefficient_pos hp
    (reuse C c main e hd hi scalarCoefficient tracePower (suppliedTests C c main f e hd hi)) x

omit [Nontrivial N.V] in
set_option maxHeartbeats 900000 in
theorem solved_path (R : N.Restriction) (D : R.child.Chief) {δ k : ℕ}
    (e : D.activeSlots → ℕ) (hd : ∏ i, e i ≤ δ)
    (hi : ∀ i, Simple.minIndex (D.movingType i) ≤ (e i ^ 2)^k)
    (hp : ¬ p ∣ Nat.card N.action.left.range) (x : R.child.VectorPair) :
    let _ := R.child.dimension_pos_iff.mp R.positive
    let _ := Fintype.ofFinite (Whole D c main (orbits D))
    let A := joined D c main
    let L := entries D c main e hd hi scalarCoefficient tracePower traceCoefficient_pos
      (R.coprime_image hp)
      (reuse D c main e hd hi scalarCoefficient tracePower (suppliedTests D c main f e hd hi))
    MatchTable.entryWork A x L ≤ (2*N.dimension + δ + 3)^power k scalarCoefficient tracePower ∧
    ∀ z, (MatchTable.input A x L).Good (Fintype.card P) z →
      x.Good (Frame.Coordinate.finish D.simple x z) := by
  let _ := R.child.dimension_pos_iff.mp R.positive
  let _ := Fintype.ofFinite (Whole D c main (orbits D))
  exact along_path R D c main e hd hi traceCoefficient_pos tracePower hp x
    (suppliedTests D c main f e hd hi)

end Nonmodular
end Native
end
end GI.LogSquared.Coordinates
