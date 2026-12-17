import Isomorphism.FPT
import Isomorphism.Enumeration.Chief.Columns.Solution

/-!
# From the measured lifts to graph isomorphism

The action can be ambiguous by a scalar on each generator. The check
includes the ambient compatibility proof, the actual coordinate columns
and the ordered fixed reply before the application to graph pairs.
-/

open GI.RAM.First.Quartic.Inflation.Affine.Terminal

#check @Parsed.lifts
#check @fixed_visible
#check @GI.enumeration_of_cfsg
#check @GI.fpt_of_cfsg

#print axioms GI.RAM.First.Quartic.Inflation.Affine.Terminal.MixedMatrix.witness
#print axioms GI.RAM.First.Quartic.Inflation.Affine.Terminal.MixedMatrix.family
#print axioms GI.RAM.First.Quartic.Inflation.Affine.Terminal.MixedMatrix.induced
#print axioms GI.RAM.First.Quartic.Inflation.Affine.Terminal.Point.indexed_eq
#print axioms GI.RAM.First.Quartic.Inflation.Affine.Terminal.Point.projected
#print axioms GI.RAM.First.Quartic.Inflation.Affine.Terminal.Shown.fromAmbient
#print axioms GI.RAM.First.Quartic.Inflation.Affine.Terminal.Point.agrees
#print axioms GI.RAM.First.Quartic.Inflation.Affine.Terminal.Parsed.liftsOfAgreement
#print axioms GI.RAM.First.Quartic.Inflation.Affine.Terminal.Parsed.lifts
#print axioms GI.RAM.First.Quartic.Inflation.Affine.Terminal.Shown.restoreVisible
#print axioms GI.RAM.First.Quartic.Inflation.Affine.Terminal.Shown.fixedWord
#print axioms GI.RAM.First.Quartic.Inflation.Affine.Terminal.Parsed.indexed
#print axioms GI.RAM.First.Quartic.Inflation.Affine.Terminal.Parsed.routing
#print axioms GI.RAM.First.Quartic.Inflation.Affine.Terminal.Parsed.allRoutes
#print axioms GI.RAM.First.Quartic.Inflation.Affine.Terminal.Parsed.prices
#print axioms GI.RAM.First.Quartic.Inflation.Affine.Terminal.Parsed.withLifts
#print axioms GI.RAM.First.Quartic.Inflation.Affine.Terminal.branch_visible
#print axioms GI.RAM.First.Quartic.Inflation.Affine.Terminal.fixed_visible_of_branch
#print axioms GI.RAM.First.Quartic.Inflation.Affine.Terminal.fixed_visible
#print axioms GI.Vector.Affine.Frame.Chief.AtomRow.Routing.solution
#print axioms GI.enumeration_of_cfsg
#print axioms GI.fpt_of_cfsg
