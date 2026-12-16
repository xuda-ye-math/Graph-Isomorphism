import GITheory.FPT.Classification
import GITheory.FPT.Local
import Isomorphism.First.Quartic.Aligned.Joined.Terminal
import GIMachine.Quartic.Aligned.Common.Call

/-!
# Raw final comparison on a correct fixed packet

Both tests for surjectivity follow from the fixed point. Thus the
last trial uses the checked paired routine with no empty-case
shortcut. The following equations identify its precise requests,
ordered response and decoding function.
-/

noncomputable section

namespace GI.Quartic.Joined

open GI.RAM GI.RAM.QuarticJoined
open GI.RAM.Quartic.Aligned.Common (Call response)
open GI.Bound GI.Simple GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open GI.Faithful.Ordinary.Frame GI.Height GI.Tasks

variable {d a e : ℕ} {j v : Internal d} {F : Frame v} {R : Frame j}
    {p : Monomial} {r : Tables.Rates} {c : Rules}
    (x : F.RowSource) (ord : ExceptionalOrder.{0} d a)
    (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (h : x.Contains true) (A B : (x.presented true).Side)
    (ha : x.Aligned true A) (hb : x.Aligned true B)
    {u : Perm (F.markCount true)} (l : A.Ready B u)
    (hl : (x.joinLate main estimates h A B ha hb).Correct l)
    (scope : R.Raised F p e) (U : Raised.Budget a p e r c j)
    (T : Tables.Reduction r d) (f : R.ShortAnswers c)

def endCall (hl : (x.joinLate main estimates h A B ha hb).Correct l) : Call where
  J := CommonData.Job.ofReady x l (x.commonCuts main estimates h B hb l.packet.C)
  hU := hl.first_top
  hV := hl.second_top

def checkedPair : R.ShortProgram c (Answer (endCall x main estimates h A B ha hb l hl).K) :=
  let p := endCall x main estimates h A B ha hb l hl
  p.B.checked ord scope U
    (x.common_displayed ord main estimates h B hb l.packet.C l.first l.second
      hl.first_top hl.second_top) T
    (p.J.T.original l.first.rep)⁻¹
    (p.J.T.original (l.packet.C.synchronize l.first l.second))⁻¹

theorem checkedPair_short :
    let q := checkedPair x ord main estimates h A B ha hb l hl scope U T
    Tables.Compact ((F.degree + F.markCount true)+(F.degree + F.markCount true)) (q.run f) := by
  let g := endCall x main estimates h A B ha hb l hl
  exact g.B.checked_short ord scope U
    (x.common_displayed ord main estimates h B hb l.packet.C l.first l.second
      hl.first_top hl.second_top) T
    (g.J.T.original l.first.rep)⁻¹
    (g.J.T.original (l.packet.C.synchronize l.first l.second))⁻¹ f

set_option maxHeartbeats 800000 in
theorem checkedPair_eq :
    (x.commonTrial ord main estimates h B hb l.packet.C l.first l.second).solve ord scope U T =
    (checkedPair x ord main estimates h A B ha hb l hl scope U T).bind
      fun w => .done ((endCall x main estimates h A B ha hb l hl).decode w) := by
  let C := l.packet.C
  have eq : x.commonTrial ord main estimates h B hb C l.first l.second =
      C.compare (x.commonCuts main estimates h B hb C) l.first l.second
        hl.first_top hl.second_top
        (x.common_displayed ord main estimates h B hb C l.first l.second
          hl.first_top hl.second_top) := by
    rw [RowSource.commonTrial,dite_eq_left ((C.numbered.topTest_iff _ _).mpr hl.first_top),
      dite_eq_left ((C.numbered.topTest_iff _ _).mpr hl.second_top)]
  exact congrArg (fun v => v.solve ord scope U T) eq

end GI.Quartic.Joined
