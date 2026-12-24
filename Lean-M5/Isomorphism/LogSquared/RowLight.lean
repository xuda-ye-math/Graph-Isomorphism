import Isomorphism.LogSquared.RowReply

/-!
# Install the light comparisons before a permutation source is available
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

private theorem narrow_scalar (m W : ℕ) :
    W+Cutoff.threshold m ^ 2+(Cutoff.slots m+2) ≤ 259*(W+Cutoff.slots m) := by
  have hs : 64 ≤ Cutoff.slots m := le_max_left _ _
  have hl : 129 * Nat.clog 2 (m+2) ≤ Cutoff.slots m := le_max_right _ _
  have := Cutoff.threshold_square m
  omega

variable {n : ℕ} (hgen : listGroup (generatorsAt C c main a n) = cut C c main a)

set_option maxHeartbeats 750000 in
theorem light_stack_width :
    LinearLayout.mass (tableAt C c main a hgen)
      ((original C c main a).costs c main (orbits C) _ hgen) +
        Cutoff.threshold N.action.weight ^ 2 + (Cutoff.slots N.action.weight + 2) ≤
      259 * lightCharge C c main (orbits C) (original C c main a) := by
  unfold tableAt Row.tableAt Row.costs
  rw [Row.mass_eq]
  exact narrow_scalar _ _

variable (T : Extension C c main a hgen) (D : atlasAt C c main a hgen)
    (hl : ∀ i, (original C c main a).costs c main (orbits C) _ hgen i <
      Cutoff.threshold N.action.weight)
    (hn : N.dimension ≤ n)

set_option maxHeartbeats 2200000 in
def narrowReply (v z : (joined C c main).W a) :
    Dispatch.Result ((original C c main a).thinRequest c main (orbits C) _ hgen D hl
      T.model T.basis v z).solutions 0
        (allowanceAt C c main a scalarCoefficient * (N.action.weight+n+2)^tracePower) := by
  let _ := C.fieldEquality
  let R := original C c main a
  unfold allowanceAt
  exact traceReply (m := N.action.weight) (N := n) (j := 132+widthPower+4)
    (K := lightCharge C c main (orbits C) (original C c main a)) D (R.narrow c main (orbits C) _ hgen hl) T.model T.basis main c f
    (R.joint c main (orbits C) _ hgen) v z C.scalarBasis
    ((field_bound C).trans hn) (dimension_bound C c main a T.basis)
    (light_stack_width C c main a hgen)

set_option maxHeartbeats 750000 in
def suppliedTests : Tests C c main e hd hi scalarCoefficient tracePower :=
  fun j hl => narrowReply C c main j f (generated C c main e hd hi j)
    (PreSource.supplied C c main (available C e hd hi) j)
    (PreSource.chartsAt C c main (available C e hd hi) j) hl
    (Nat.le_add_right N.dimension (δ^(2*k)))

end Nonmodular
end Native
end
end GI.LogSquared.Coordinates
