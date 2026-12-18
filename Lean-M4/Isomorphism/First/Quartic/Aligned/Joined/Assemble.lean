import GITheory.FPT.Classification
import GITheory.FPT.Local
import Isomorphism.First.Quartic.Aligned.Joined.AcceptRun
import Isomorphism.First.Quartic.Aligned.Joined.Return
import Isomorphism.First.Quartic.Aligned.Joined.Realization

/-!
# Assembly around the two raw subroutines

The last paired test need only return its checked answer and the
ordinary subroutine need only return the meeting on the common action.
Both can pass the previous packet through unchanged. The framework
supplies both exact decoders, including their lengths and prices.
-/

noncomputable section

namespace GI.Quartic.Joined

open GI.RAM GI.RAM.QuarticJoined
open GI.Bound GI.Simple GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open GI.Faithful.Ordinary.Frame GI.Height GI.Tasks

universe n i

variable {d a e : ℕ} {j v w : Internal d} {F : Frame v} {R : Frame j} {H : Frame w}
    {p : Monomial} {r : Tables.Rates} {c : Rules}
    {D : Branch.{n,i,0}} {y : D.Node}
    (go : D.Calls (fun q : R.Request c => q.val.Reply) y)
    (x : F.RowSource) (ord : ExceptionalOrder.{0} d a)
    (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (h : x.Contains true) (A B : (x.presented true).Side)
    (ha : x.Aligned true A) (hb : x.Aligned true B)
    {u : Perm (F.markCount true)}
    (entry : H.Entry F) (scope : R.Raised F p e)
    (grant : Raised.Grant a p e r c j) (hd : 5 ≤ d) (send : H.Sends D y a)
    (T : Tables.Reduction r d) (ht : T.Correct) (hp : T.Priced) (fee : ℕ)
    {K : ℕ} {E X : Type*} (b : Bus K E X (R.Request c))
    (root : Bits) (P : Pipeline) (f : R.ShortAnswers c) (cost : ℕ)

open GI.RAM.QuarticJoined.Diagonal

def complete (K : ℕ) (P : Pipeline) (op : Acceptance) (back : Rebuild) : Pipeline :=
  { P with finalTrial := acceptBlock K P.finalTrial op, ordinary := restoreBlock K P.ordinary back }

structure RawEnd (u : Perm (F.markCount true)) : Prop where
  paired : ∀ (l : A.Ready B u) (hl : (x.joinLate main estimates h A B ha hb).Correct l),
    let q := checkedPair x ord main estimates h A B ha hb l hl scope grant.toBudget T
    ValidShort f q →
    b.Runs P.finalTrial ((data root A B u).ready l)
      (rawResponse x main estimates h A B ha hb l hl root (q.run f)) (q.requests f) cost
  meeting : ∀ (l : A.Ready B u) (z : GeneratorCoset l.packet.C.group),
    (x.joinLate main estimates h A B ha hb).Correct l →
    z.solutions = l.packet.C.agreeing
      (x.commonCuts main estimates h B hb l.packet.C) l.first l.second →
    z.generators.length ≤ (F.degree+F.markCount true)^2 →
    let g := x.aligned_call go main estimates h B hb l.packet.C l.packet.right z l.second
      ord entry scope grant hd send fee
    ValidShort f g.body →
    b.Runs P.ordinary (Driver.frame ((data root A B u).ready l) ++ present l.packet.C.host z)
      (joined root A B u l (g.body.run f)) (g.body.requests f) cost

def terminalCost (op : Acceptance) (back : Rebuild) (s n : ℕ) :=
  1+cost+max (acceptCost root op s n) (rebuildCost root back s n)

variable {go x ord main estimates h A B ha hb entry scope grant hd send T fee b root P f cost}
    (W : RawEnd go x ord main estimates h A B ha hb entry scope grant hd send T fee
      b root P f cost u)
    (op : Acceptance) (back : Rebuild)

include W in
theorem RawEnd.terminal {cap : ℕ}
    (hu : terminalCost root cost op back F.degree (F.markCount true) ≤ cap) :
    Terminal go x ord main estimates h A B ha hb entry scope grant hd send T fee
      b root (complete K P op back) f cap u := by
  constructor
  · intro l hl _ hv
    have hr := accept_run x ord main estimates h A B ha hb l hl scope grant.toBudget T f
      root op (W.paired l hl) hv
    exact hr.le ((Nat.add_le_add_left (le_max_left _ _) _).trans hu)
  intro l z hl hz hw _ hv
  have hr := restored_run go x ord main estimates h hb entry scope grant hd send
    fee f back l z (W.meeting l z hl hz hw hv)
  exact hr.le ((Nat.add_le_add_left (le_max_right _ _) _).trans hu)

include W in
theorem RawEnd.components {cap : ℕ}
    (start : Start A B u b root P (x.initialTrial ord A B u)
      ord scope grant.toBudget T f cap)
    (checks : Checks A B u b root P (x.firstTrial ord main estimates h A B ha)
      (x.secondTrial ord main estimates h A B hb) ord scope grant.toBudget T f cap)
    (hu : terminalCost root cost op back F.degree (F.markCount true) ≤ cap) :
    Components go x ord main estimates h A B ha hb entry scope grant hd send T fee
      b root (complete K P op back) f cap u :=
  ⟨⟨start.initialRun,start.accept⟩,⟨checks.left,checks.right,checks.prepare⟩,
    W.terminal op back hu⟩

end GI.Quartic.Joined
