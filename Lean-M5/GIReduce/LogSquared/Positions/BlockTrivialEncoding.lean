import GIReduce.LogSquared.Positions.BlockCarrier

/-!
# Empty block tables distinguish the slices of a vanishing radical grade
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


variable {F H I X : Type} [Field F] [Group H] (D : Centers F H I) (π : G →* H)
    (ρ : RightAction G X) (x y : I → X)

def empty_encoding [IsEmpty I] (he : p.ambient = ⊥) :
    Encoding D π ρ x y p.slices (slice p.band p.left) (slice p.band p.right) where
  read _ i := isEmptyElim i
  left := funext fun i => isEmptyElim i
  right := funext fun i => isEmptyElim i
  equivariant i := isEmptyElim i
  carrier := p.carrier
  source := p.slice_mem _
  target := p.slice_mem _
  stable := p.closed
  separates := fun _ hw _ hv _ => (p.only_zero he hw).trans (p.only_zero he hv).symm

end Layer

end Sections

end Blocks

end Mixed
end GI.LogSquared.Positions
end

