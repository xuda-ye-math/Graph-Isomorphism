import GITheory.FPT.Classification
import GITheory.FPT.Local
import Isomorphism.First.Quartic.Aligned.Joined.Terminal

/-!
# Complete control for the joined comparison

This theorem uses only the local blocks for the individual queries
and their input and output conversions. The controller itself supplies
the loop, rank selection, synchronization and ordered substitution of
request logs. The same block works for all finite groups and heights.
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

structure Components (u : Perm (F.markCount true)) : Prop where
  start : Start A B u b root P (x.initialTrial ord A B u)
    ord scope grant.toBudget T f cost
  checks : Checks A B u b root P (x.firstTrial ord main estimates h A B ha)
    (x.secondTrial ord main estimates h A B hb) ord scope grant.toBudget T f cost
  terminal : Terminal go x ord main estimates h A B ha hb entry scope grant hd send T fee
    b root P f cost u

def runCost (router : Router) (s n : ℕ) := 1+fixedCost root router cost s n+(7+2*cost)

variable {go x ord main estimates h A B ha hb entry scope grant hd send T fee b root P f cost}
    (S : Components go x ord main estimates h A B ha hb entry scope grant hd send T fee
      b root P f cost u) (router : Router)

include S in
theorem Components.run (ht : T.Correct) (hp : T.Priced)
    (hv : ValidShort f (x.joinedComparison go ord main estimates h A B ha hb
      entry scope grant hd send T ht hp fee u).body) :
    let q := (x.joinedComparison go ord main estimates h A B ha hb
      entry scope grant hd send T ht hp fee u).body
    b.Runs (P.solve router K) root (reply (A.covers B) (q.run f))
      (q.requests f) (runCost root cost router F.degree (F.markCount true)) := by
  let test := x.settle ord main estimates h A B ha hb u scope grant.toBudget T fee
  let next := (x.afterSettled go ord main estimates h A B ha hb
    entry scope grant hd send T ht hp fee (test.run f)).body
  simp only [ValidShort,RowSource.joinedComparison,Branch.Fragment.afterLocal,
    Query.requests_bind,Query.run_bind] at hv ⊢
  change ∀ y ∈ test.requests f ++ next.requests f, y.val.Good (f y) at hv
  have hv₁ : ValidShort f test := fun i hi => hv i (List.mem_append_left _ hi)
  have hv₂ : ValidShort f next := fun i hi => hv i (List.mem_append_right _ hi)
  have first := fixed_run A B u b root P router (x.initialTrial ord A B u)
    (x.firstTrial ord main estimates h A B ha) (x.secondTrial ord main estimates h A B hb)
    ord scope grant.toBudget T fee f cost (x.joinLate main estimates h A B ha hb)
    (x.initial_exact ord A B u) (x.firstTrial_exact ord main estimates h A B ha hb)
    (x.secondTrial_exact ord main estimates h A B ha hb) ht hp S.start S.checks hv₁
  exact first.seq (S.terminal.run ht hp (test.run f)
    (x.settle_exact ord main estimates h A B ha hb u scope grant.toBudget T fee f ht hp hv₁) hv₂)

end GI.Quartic.Joined
