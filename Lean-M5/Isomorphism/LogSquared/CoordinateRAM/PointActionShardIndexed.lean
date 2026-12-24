import Isomorphism.LogSquared.CoordinateRAM.PointActionStepReindex
import Isomorphism.LogSquared.CoordinateRAM.PointActionShardStep

/-! # Read the compressed operator with the native address -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.LabelScheme
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical


open GI.FiniteAlgebra GI.Vector.Affine PointBoard
open GI.FiniteAlgebra.ExtensionRows
open scoped TensorProduct
namespace JobTape

open GI.Vector.Coordinates
variable (v : ChiefJob) (i : Index v) (z : ShardAt v i) (k : Fin (cellCount v i (.inl z)))

theorem shard_index (g : v.D.slotFix z.val.val)
    (hg : letterPerm v.D z.val.val z.property g = shardPerm v i z k) :
    Descends v i (baseSlot v i (.inl z)) (alignEnd v _ z.val.val
      (Tape.shard_eq v.D v.covers v.main (atRow v i) z) (shardLift v i z k g)) (actionAt v i (.inl z) k) := by
  exact shard_step v i z k g hg

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
