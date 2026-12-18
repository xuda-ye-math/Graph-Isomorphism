import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Fixed
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Installed
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Matches
import Isomorphism.Enumeration.Chief.Columns.Run

/-!
# Combining local comparison with the observed chart

The quotient measurements give a reading for scalar restoration. The
coset traversal starts from the given ambient generators and the chosen
label. All subgroup comparisons take place in its stabilizer.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic

-- No row traversal here inspects the recognition search.
attribute [local irreducible] Frame.Chief.letterCount

theorem fixed_visible_of_branch (branch : BranchVisible) : FixedVisible := by
  intro α Γ d z w l r hr
  let : ∀ i, Nontrivial (z i).M.V := fun i => (z i).C.nontrivial
  obtain ⟨_,hc⟩ := w.layers.jointColumns (fun i => (z i).hd) w.degree w.scale
    (fun i => (z i).main) r hr
  obtain ⟨_,v⟩ := w.restoreVisible r hc
  have hs := w.tails r hr l (w.subgroupMatches r hr)
  exact w.fixedWord r hr branch hs v

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
