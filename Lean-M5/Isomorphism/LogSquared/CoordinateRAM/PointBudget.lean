import Isomorphism.LogSquared.CoordinateRAM.PointNative
import Isomorphism.LogSquared.CoordinateRAM.PointCells

/-! # Charge the chosen cover lists before taking the quotient -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard

theorem raw_bound (a : PointBoard) {r : ℕ} (h : LinearLayout a.A a.w a.u r a.p) :
    a.points.length ≤ a.u * 2^(r^2) := by
  have hx : a.positions.length ≤ a.u :=
    a.D.positionOrder.card.le.trans h.slots
  apply le_trans _ (Nat.mul_le_mul_right _ hx)
  unfold points Layout.points
  apply GI.Query.flatMap_length_le
  intro x _
  rw [List.length_map]
  unfold locals ChartNumber.localRows
  dsimp only
  rw [List.length_map]
  exact (a.D.chart (a.A.color x)).sizes.1.trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (h.bounded x) _))

end PointBoard

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Affine GI.LogSquared.Models
open GI.Vector.Source GI.Position.Batches
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace Tape
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (C : N.Chief)
    [Nontrivial N.V] [DecidableEq P] (c : CoverFacts) (main : GI.CFSG)
    (a : (joined C c main).I)
    [Fintype (Whole C c main (orbits C))] {n : ℕ}
    (hs : slotProduct C ^ LocalBudget.exponent ≤ n ^ sourcePower)
    (t q : ℕ) (B : PreSource.Requests C c main hs t q)
    (x : (joined C c main).W a × (joined C c main).W a)

open Native.PreSource


theorem board_raw :
    (board C c main a hs).points.length ≤ Row.degree d N.action.weight :=
  PointBoard.raw_bound (board C c main a hs) (r := Cutoff.width d N.action.weight)
    ((original C c main a).linear c main (orbits C)
      ((original C c main a).scanBlocks c main (orbits C) _ (ready C c main hs a)))

theorem address_price :
    (board C c main a hs).cells.length ≤ GI.LogSquaredBudget 1024 770 N.action.weight d := by
  let M := board C c main a hs
  have size : M.cells.length = M.points.length :=
    (List.length_map _).symm.trans (congrArg List.length M.cells_eq)
  exact size.le.trans ((board_raw C c main a hs).trans (Row.degree_paid _ _))

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
