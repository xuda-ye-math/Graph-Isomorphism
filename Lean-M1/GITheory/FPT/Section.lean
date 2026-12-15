import GITheory.FPT.Height
import GITheory.Group.Height.Section.Closure

/-!
# Height bounds under the classification hypothesis alone

The local outer inequalities are now theorems for the concrete models.
Substitution removes this intermediate input from the section bounds.
-/

namespace GI.CFSG

open Height

variable {G H X : Type} [Group G] [Finite G] [Group H] [Finite H] [Finite X]

theorem section_height (main : CFSG) (hs : IsSection G H) : height H ≤ height G :=
  height.section_of_estimates main main.outer_estimates hs

theorem permutation_height (main : CFSG) (hs : IsSection (Equiv.Perm X) H) :
    height H ≤ 2^564 * Scale.cube * (Nat.log 2 (Nat.card X) + 1) :=
  height.perm_section_of_estimates main main.outer_estimates hs

end GI.CFSG
