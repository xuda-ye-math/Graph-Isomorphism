import GITheory.Abelian.Heavy.Lift
import GIReduce.Abelian.Heavy.Central.Correct
import GIReduce.Abelian.Preliminary.Quartic.Match.Visible.Slots

/-!
# Integer-mass and transport results used in PP 12·2

The centralizer and row action theorems concern the supplied cover and
the explicit ordered boards. They do not give the RAM execution bound.
-/

namespace GI.Verification.QuarticOrderedMarks

open GI.Abelian.Heavy
open GI.Abelian.Preliminary.Cover.Chart

#print axioms Accept.split
#print axioms strict_iff
#print axioms Layer.sound
#print axioms Layer.complete
#print axioms Compute.Central.Board.centralizer_eq
#print axioms Valid.prepare_eq
#print axioms Valid.markWidth_log
#print axioms Valid.letters_fixed
#print axioms Valid.slot_destination
#print axioms Valid.motion_rows
#print axioms Valid.motion_marks

end GI.Verification.QuarticOrderedMarks
