import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Bridge

/-!
# The relative source and the exact word for a fixed row
-/

open GI.RAM.First.Quartic.Inflation.Affine.Terminal

example : BranchVisible → FixedVisible := @fixed_visible_of_branch
#check @fixed_visible_of_branch

#print axioms GI.RAM.First.Quartic.Inflation.Affine.Terminal.Point.relative
#print axioms GI.RAM.First.Quartic.Inflation.Affine.Terminal.Point.reindexed
#print axioms GI.RAM.First.Quartic.Inflation.Affine.Terminal.Point.precise
#print axioms GI.RAM.First.Quartic.Inflation.Affine.Terminal.Shown.subgroupMatches
#print axioms GI.RAM.First.Quartic.Inflation.Affine.Terminal.Shown.restoreVisible
#print axioms GI.RAM.First.Quartic.Inflation.Affine.Terminal.Shown.tails
#print axioms GI.RAM.First.Quartic.Inflation.Affine.Terminal.Shown.fixedWord
#print axioms GI.RAM.First.Quartic.Inflation.Affine.Terminal.fixed_visible_of_branch
