import GITheory.FPT.Classification
import GITheory.FPT.Local
import Isomorphism.First.Quartic.Aligned.Joined.Billing

/-!
# Physical evaluation of the late expanded comparison

The canonical solver has a fixed single-controller realization from
three raw tests, the last paired test and one recursive ordinary meeting.
It returns the exact ordered request log with a uniform polynomial local
overhead. The additive expansion cost includes the recursive requests.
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
    (tail : Bits) (f : R.ShortAnswers c) (cost : ℕ)
    (ops : Controller) (M : Raw)

open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval)

abbrev stageRoot := headed (s.left z) (s.right z) tail

abbrev StageTests :=
  Tests (s.source z) ord main estimates (s.contains z) (s.left z) (s.right z)
    (s.left_aligned z) (s.right_aligned z) scope grant T b tail f cost M (s.twist z)

abbrev StageEnd :=
  RawEnd go (s.source z) ord main estimates (s.contains z) (s.left z) (s.right z)
    (s.left_aligned z) (s.right_aligned z)
    entry scope grant hd send T fee b (stageRoot s z tail) (direct ops M K) f cost (s.twist z)

variable {go ord main estimates entry scope grant hd send T fee b tail f cost M}

set_option maxHeartbeats 600000 in
theorem physical_solver (ht : T.Correct) (hp : T.Priced)
    (tests : StageTests s z ord main estimates scope grant T b tail f cost M)
    (last : StageEnd go s z ord main estimates entry scope grant hd send T fee b tail f cost ops M)
    (hv : ValidShort f (s.solveExpanded go z ord main estimates entry scope grant hd send
      T ht hp fee).body) (per : ℕ)
    (hc : ∀ t ∈ (s.solveExpanded go z ord main estimates entry scope grant hd send
      T ht hp fee).body.requests f, b.cost t ≤ per) :
    let q := s.solveExpanded go z ord main estimates entry scope grant hd send T ht hp fee
    ∃ n, Eval b.channel (machine ops M K) (b.slot (stageRoot s z tail))
      (b.slot (reply ((s.left z).covers (s.right z)) (q.body.run f)))
      ((q.body.requests f).flatMap b.trace) n ∧
      n ≤ ops.constant*(scale (stageRoot s z tail) cost F.degree (F.markCount true))^ops.exponent +
        (requestsBound a p r j F.degree (F.markCount true) +
          ((q.visits f).map (fun t => ((go t).requests f).length)).sum)*per := by
  have W : AtStage go s z ord main estimates entry scope grant hd send T fee b
      (stageRoot s z tail) (wired ops M K) f
      (allowance ops (stageRoot s z tail) cost F.degree (F.markCount true)) :=
    raw_components ops ht hp tests last
  obtain ⟨n,hr,hp⟩ := W.eval ops.select ht hp hv per hc
  exact ⟨n,hr,hp.trans (Nat.add_le_add_right
    (control_le ops (stageRoot s z tail) cost F.degree (F.markCount true)) _)⟩

end GI.Quartic.Joined
