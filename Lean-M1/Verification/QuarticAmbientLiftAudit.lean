import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Lifts

/-!
# From a section transversal to a numbered list of ambient projectors

The charges here are for formation of the lifts by row elimination
and for the final algebra splitting. The production of input arrays
and the implementation of the arithmetic remain separate.
-/

open GI.Vector.Coordinates GI.Vector.Affine.Frame
open GI.Vector.Coordinates.Decompose.Effective.Spectrum

#print axioms FourthPower.onFourth_injective
#print axioms FourthPower.onFourth_apply
#print axioms profile_image
#print axioms familyEmbedding
#print axioms chief_ambient
#print axioms ChiefSection.Action.intertwines_iff
#print axioms ChiefSection.Action.has_solution
#print axioms ChiefSection.Action.projected_solution
#print axioms ChiefSection.Action.cost
#print axioms ChiefSection.Action.selected_spec
#print axioms ordered_lifts
