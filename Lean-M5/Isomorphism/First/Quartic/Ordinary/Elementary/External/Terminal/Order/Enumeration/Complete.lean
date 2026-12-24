import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Branch
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Bridge

/-!
# Visibility of the complete answer at a fixed label
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

theorem fixed_visible : FixedVisible :=
  fixed_visible_of_branch branch_visible

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
