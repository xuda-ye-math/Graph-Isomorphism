import Isomorphism.Quartic.Affine.Digit.Provider

/-!
# Execution of the ordered digit restart

A comparison updates the right multiplier and the live generators.
The final cursor returns the word of the mathematical recursion, not
just a subgroup with the same order.
-/

namespace GI.Verification.QuarticAffineDigitAudit

open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.Quartic.Inflation (engine)

theorem digit_program (i : ℕ) (solve : Solvable.Solver) : Digit.Runs i engine :=
  Digit.runs i solve

#print axioms Digit.Cursor.tape_last
#print axioms Digit.Live.classify
#print axioms Digit.Live.terminate
#print axioms Digit.Live.update
#print axioms Digit.Live.resume
#print axioms Digit.Witness.prepare
#print axioms Digit.Witness.advance_run
#print axioms Digit.advances
#print axioms Digit.Cursor.wire_bound
#print axioms Digit.Cursor.transition
#print axioms Digit.Cursor.execute
#print axioms digit_program

end GI.Verification.QuarticAffineDigitAudit
