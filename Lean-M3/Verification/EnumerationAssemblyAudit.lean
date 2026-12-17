import Isomorphism.Enumeration.Labels
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Bridge

/-!
# Common implementation of the encoded and row specifications
-/

namespace GI.Verification.EnumerationAssembly

open GI.RAM.First.Quartic.Inflation.Affine.Terminal

example : CFSG.Factors → FixedVisible → UniformEnumerationGI := @Enumeration.of_fixed

theorem of_branch (h : CFSG) (step : BranchVisible) : UniformEnumerationGI :=
  Enumeration.of_fixed h.factors (fixed_visible_of_branch step)

#print axioms of_branch
#check @Enumeration.of_fixed
#check @of_branch

end GI.Verification.EnumerationAssembly

#print axioms GI.Enumeration.uniform_of_payload
#print axioms GI.Enumeration.Table.fixed_witness
#print axioms GI.Enumeration.Table.uniform_of_fixed
#print axioms GI.Enumeration.of_implementations
#print axioms GI.Enumeration.of_chief_formulas
#print axioms GI.Enumeration.of_fixed
#print axioms GI.Quartic.Model.Reduced.Installed.enumeration_of_execution
#print axioms GI.UniformEnumerationGI.joint
