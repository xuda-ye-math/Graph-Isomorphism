import Isomorphism.Enumeration.Install
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Installed

/-!
# The ordered action on labels

The row count and the permutations of the labels are computed from the
input. The remaining formula is the response to a single fixed row of
that same action. It receives no table, width or projectors as advice.
-/

namespace GI.Enumeration

open GI.RAM.First.Quartic.Inflation.Affine.Terminal

theorem of_fixed (main : GI.CFSG.Factors) (fixed : FixedVisible) :
    UniformEnumerationGI :=
  of_chief_formulas main fixed labels_visible

end GI.Enumeration
