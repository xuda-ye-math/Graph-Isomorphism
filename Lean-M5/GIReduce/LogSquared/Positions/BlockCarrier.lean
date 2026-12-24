import GIReduce.LogSquared.Positions.BlockLayerInput

/-!
# Only submodules of the actual band modulo the cut need to be distinguished
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
namespace Sections
open Module Discrepancy FrameTree.Levels Coupling
variable {A k G : Type} [Ring A] [Field k] [Algebra k A] [Group G]

namespace Layer
variable (p : Layer A k G)

abbrev ambient := p.band.map (cut p.band).mkQ

def carrier := {w : Submodule A (p.W ⧸ cut p.band) | w ≤ p.ambient}

theorem slice_mem (X : Submodule A p.W) : slice p.band X ∈ p.carrier :=
  Submodule.map_mono (show X ⊓ p.band ≤ p.band from inf_le_right)

theorem closed (w : Submodule A (p.W ⧸ cut p.band)) (hw : w ∈ p.carrier) (g : G) :
    p.slices.act w g ∈ p.carrier := by
  let Q := p.action.quotient (C := cut p.band) (p.action.stable_cut p.stable)
  exact (Q.monotone g (show w ≤ p.ambient from hw)).trans
    (p.action.slice_ambient p.stable g).le

theorem only_zero (he : p.ambient = ⊥) {w : Submodule A (p.W ⧸ cut p.band)}
    (hw : w ∈ p.carrier) : w = ⊥ :=
  eq_bot_iff.mpr ((show w ≤ p.ambient from hw).trans he.le)

theorem trivial_slice (he : p.ambient = ⊥) (g : G) :
    p.slices.act (slice p.band p.left) g = slice p.band p.right :=
  (p.only_zero he (p.closed _ (p.slice_mem p.left) g)).trans
    (p.only_zero he (p.slice_mem p.right)).symm

theorem zero_band (he : p.band = ⊥) : p.ambient = ⊥ := by
  unfold ambient
  rw [he, Submodule.map_bot]

end Layer

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

