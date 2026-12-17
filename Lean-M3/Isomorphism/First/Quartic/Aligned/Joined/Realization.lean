import GITheory.FPT.Classification
import GITheory.FPT.Local
import Isomorphism.First.Quartic.Aligned.Joined.Polynomial

/-!
# Evaluation of the structural expanded solver

The evaluated fragment is precisely the one used at a late stage.
The log is the ordered expansion of its short requests. A uniform
upper bound for each expansion is sufficient to price it using the
structural call bound, even if a short request makes several calls.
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
    (s : F.Stage true) (z : GeneratorCoset (v.cover.group × v.cover.group))
    (ord : ExceptionalOrder.{0} d a)
    (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (entry : H.Entry F) (scope : R.Raised F p e)
    (grant : Raised.Grant a p e r c j) (hd : 5 ≤ d) (send : H.Sends D y a)
    (T : Tables.Reduction r d) (ht : T.Correct) (hp : T.Priced) (fee : ℕ)
    {K : ℕ} {E X : Type*} (b : Bus K E X (R.Request c))
    (root : Bits) (P : Pipeline) (f : R.ShortAnswers c) (cost : ℕ)

open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval)

abbrev AtStage :=
  Components go (s.source z) ord main estimates (s.contains z)
    (s.left z) (s.right z) (s.left_aligned z) (s.right_aligned z)
    entry scope grant hd send T fee b root P f cost (s.twist z)

def requestsBound (a : ℕ) (p : Monomial) (r : Tables.Rates) (j : Internal d) (m n : ℕ) :=
  RowSource.joinedCalls (Iteration.count m n)
    ((Raised.comparisonCalls a p r).eval (Scales.mk d).P j.measure)

variable {go s z ord main estimates entry scope grant hd send T fee b root P f cost}
    (C : AtStage go s z ord main estimates entry scope grant hd send T fee b root P f cost)

theorem Bus.eval_of_price {L : Type*} {u : Bus K E X L} {m : Block} {r w : Bits}
    {l : List L} {cost work calls per : ℕ}
    (run : u.Runs m r w l cost) (price : cost ≤ work)
    (cap : l.length ≤ calls) (hc : ∀ q ∈ l, u.cost q ≤ per) :
    ∃ n, Eval u.channel m (u.slot r) (u.slot w) (l.flatMap u.trace) n ∧
      n ≤ work + calls*per := by
  obtain ⟨n,he,hn⟩ := run
  exact ⟨n,he,hn.trans (Nat.add_le_add price
    ((Query.map_sum_le _ _ per hc).trans (Nat.mul_le_mul_right _ cap)))⟩

section

variable {x : F.RowSource} {h : x.Contains true} {A B : (x.presented true).Side}
    {ha : x.Aligned true A} {hb : x.Aligned true B}
    {u : Perm (F.markCount true)}
    (Y : Components go x ord main estimates h A B ha hb entry scope grant hd send T fee
      b root P f cost u)

include Y in
theorem Components.eval (router : Router) (ht : T.Correct) (hp : T.Priced)
    (hv : ValidShort f (x.joinedComparison go ord main estimates h A B ha hb entry scope grant hd send
      T ht hp fee u).body) (per : ℕ)
    (hc : ∀ q ∈ (x.joinedComparison go ord main estimates h A B ha hb entry scope grant hd send
      T ht hp fee u).body.requests f, b.cost q ≤ per) :
    let q := (x.joinedComparison go ord main estimates h A B ha hb entry scope grant hd send T ht hp fee u)
    ∃ n, Eval b.channel (P.solve router K) (b.slot root)
      (b.slot (reply (A.covers B) (q.body.run f)))
      ((q.body.requests f).flatMap b.trace) n ∧
      n ≤ factor router*(scale root cost F.degree (F.markCount true))^power router +
        (requestsBound a p r j F.degree (F.markCount true) +
          ((q.visits f).map (fun t => ((go t).requests f).length)).sum)*per := by
  let g := x.joinedComparison go ord main estimates h A B ha hb entry scope grant hd send
    T ht hp fee u
  exact Bus.eval_of_price (Components.run Y router ht hp hv)
    (runCost_le root cost router F.degree (F.markCount true)) (g.requests f trivial) hc

end

set_option maxHeartbeats 600000 in
include C in
theorem AtStage.eval (router : Router) (ht : T.Correct) (hp : T.Priced)
    (hv : ValidShort f (s.solveExpanded go z ord main estimates entry scope grant hd send
      T ht hp fee).body) (per : ℕ)
    (hc : ∀ q ∈ (s.solveExpanded go z ord main estimates entry scope grant hd send
      T ht hp fee).body.requests f, b.cost q ≤ per) :
    let q := (s.solveExpanded go z ord main estimates entry scope grant hd send T ht hp fee)
    ∃ n, Eval b.channel (P.solve router K) (b.slot root)
      (b.slot (reply ((s.left z).covers (s.right z)) (q.body.run f)))
      ((q.body.requests f).flatMap b.trace) n ∧
      n ≤ factor router*(scale root cost F.degree (F.markCount true))^power router +
        (requestsBound a p r j F.degree (F.markCount true) +
          ((q.visits f).map (fun t => ((go t).requests f).length)).sum)*per := by
  unfold AtStage at C
  unfold Stage.solveExpanded at hv hc ⊢
  exact Components.eval C router ht hp hv per hc

end GI.Quartic.Joined
