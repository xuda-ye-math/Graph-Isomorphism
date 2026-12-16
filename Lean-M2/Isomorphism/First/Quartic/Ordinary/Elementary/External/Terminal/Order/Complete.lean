import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Bridge

/-!
# Correctness of the ordered reply for every fixed label

The nonzero linear solution found by elimination agrees with the
specified action after projection, up to one scalar per generator.
This is exactly the ambiguity allowed by the line computation. The
recovery program observes the action on the original vector space.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic

theorem fixed_visible : FixedVisible := by
  intro α Γ d z w _labels r hr
  let : ∀ i, Nontrivial (z i).M.V := fun i => (z i).C.nontrivial
  exact w.exactFixed r hr (fun i j => (z i).agrees_fourth (r i) j)

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
