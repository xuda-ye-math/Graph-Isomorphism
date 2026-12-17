import GIMachine.Window.Enumeration.Price
import GITheory.Bound.Enumeration.Tree

/-!
# Absolute exponents in the short-action and recursion estimates
-/

open GI

example (d : ℕ) : Enumeration.workScale d = 2 ^ (d * Nat.clog 2 (d + 2)) := rfl
example : Enumeration.workScale 0 = 1 := by decide
example : Enumeration.workScale 5 = 32768 := by decide

#print axioms GI.Enumeration.factorial_le_work
#print axioms GI.Enumeration.request_le_work
#print axioms GI.Enumeration.threshold_iff
#print axioms GI.Enumeration.rejected_limit
#print axioms GI.Enumeration.machine_branches
#print axioms GI.Enumeration.tree_cost
#print axioms GI.RAM.EnumerationWindow.direct_run
#print axioms GI.RAM.EnumerationWindow.direct_scaled
#print axioms GI.RAM.EnumerationWindow.small_scaled
#print axioms GI.RAM.EnumerationWindow.visible
