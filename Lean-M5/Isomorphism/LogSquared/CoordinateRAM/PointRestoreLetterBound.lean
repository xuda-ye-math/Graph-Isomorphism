import Isomorphism.LogSquared.CoordinateRAM.PointRestoreDisplay

/-! # Pay for full annihilator lists from the existing square-width allowance -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates Module
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq
variable (a : PointBoard) (z : GeneratorCoset a.fixedGroup)

open GI.LogSquared.Positions

theorem listedBound {r m : ℕ} (L : LinearLayout a.A a.w a.u r a.p)
    (hm : 2 ^ (r^2) ≤ m) (y : (regular a z).Frame) :
    (regular a z).length ((regular a z).listedDual (roll a z) y) + 1 ≤ m^4 := by
  have hn : Fintype.card (Heavy a.A a.w a.u) ≤ 2^r :=
    (Fintype.card_subtype_le _).trans (L.slots.trans ((Nat.le_add_right a.u 2).trans
      ((Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_right (by decide) L.cutoff))))
  let _ : ∀ i, Finite ((regular a z).E i) :=
    fun i => (heavy_finite a.D (inclusion a z) (tags a z) i).finite
  have e := Named.Catalogue.letters (roll a z) (GI.LogSquared.Positions.Mixed.Chart.width a.D
    (inclusion a z) (tags a z) L) hn
  refine le_trans ?_ (e.trans ((Nat.pow_le_pow_right (by decide : 0 < 2) ?_).trans
    ((pow_mul 2 (r^2) 4).le.trans (Nat.pow_le_pow_left hm 4))))
  · apply Nat.add_le_add_right
    exact Nat.add_le_add (List.length_filter_le _ _) (List.length_filter_le _ _)
  have hr := L.width
  nlinarith

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
