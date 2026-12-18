import Isomorphism.SingleExponential.Auxiliary.SmallTable.Dispatch
import GIReduce.Auxiliary.SingleExponential.SmallTable.Rows
import GIReduce.Auxiliary.SingleExponential.SmallTable.Whole

/-!
# The answer for a positive number of letters

The faithful letters give a numbered group whose class parameter is
the number of letters. The row program over this group is run with
every intersection answered locally. No auxiliary letters occur and
group operations carry no separate charge.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.SmallTable

open Formula First First.Image First.Quartic.Inflation GI.Faithful

namespace Problem

variable (q : Problem)

/-- The group in its own faithful numbering. -/
def numbered : Numbered q.s q.s q.G :=
  ⟨q.u, q.faithful, q.gens, q.top, EmbedsSym.gammaHat ⟨q.u, q.faithful⟩⟩

theorem numbered_action : q.numbered.action = q.u := rfl

theorem numbered_gens : q.numbered.gens = q.gens := rfl

/-- The rates of the row program. -/
def rates : Tables.Rates := ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨0, 0⟩, 0⟩

/-- The row program on the faithful letters. -/
def rowProgram (hs : 0 < q.s) : Tables.Fixed.Cmd q.numbered rates q.t (Tables.Answer q.G) :=
  GI.Auxiliary.SingleExponential.SmallTable.rowProgram q.numbered q.t rates hs hs

/-- The replies used by the row program. -/
def replies : Tables.Fixed.Replies q.numbered rates q.t :=
  GI.Auxiliary.SingleExponential.SmallTable.localReplies q.numbered q.t rates

/-- The answer when there is at least one letter. -/
def rowAnswer (hs : 0 < q.s) : Tables.Answer q.G := (q.rowProgram hs).run q.replies

theorem rowAnswer_good (hs : 0 < q.s) : q.t.Good q.s (q.rowAnswer hs) :=
  GI.Auxiliary.SingleExponential.SmallTable.rowAnswer_good q.numbered q.t rates hs hs

end Problem

end GI.RAM.Auxiliary.SingleExponential.SmallTable
