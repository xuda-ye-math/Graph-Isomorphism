import GITheory.FPT.Classification
import GITheory.FPT.Local
import Isomorphism.First.Quartic.Ordinary.Comparisons.JoinedCost
import GIReduce.Bound.Height.Joined.Quartic.Supplier

/-!
# Child charges for the canonical supplier

An increase in the quoted comparison price leaves the actual query
and visits unchanged. The result applies at either late entry.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame

open GI.Simple GI.Height GI.Tasks GI.Bound GI.Faithful.Linked

universe n i

variable {d a e : ℕ} {j v w : Internal d} {F : Frame v} {R : Frame j} {H : Frame w}
    {p : Monomial} {r : Tables.Rates} {c : Rules}
    {D : Branch.{n,i,0}} {y : D.Node}

theorem Stage.solveExpanded_pays (go : D.Calls (fun q : R.Request c => q.val.Reply) y)
    (s : F.Stage true) (z : GeneratorCoset (v.cover.group × v.cover.group))
    (ord : ExceptionalOrder.{0} d a)
    (main : GI.CFSG.Factors) (estimates : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (entry : H.Entry F) (scope : R.Raised F p e)
    (grant : Raised.Grant a p e r c j) (hd : 5 ≤ d) (send : H.Sends D y a)
    (T : Tables.Reduction r d) (ht : T.Correct) (hp : T.Priced) (fee : ℕ)
    (f : R.ShortAnswers c) :
    (s.solveExpanded go z ord main estimates entry scope grant hd send T ht hp fee).Pays f :=
  (s.source z).joinedComparison_pays go ord main estimates (s.contains z)
    (s.left z) (s.right z) (s.left_aligned z) (s.right_aligned z)
    entry scope grant hd send T ht hp fee f (s.twist z)

namespace Quartic

variable {k : ℕ} {hd : 5 ≤ d} {t : Raised.Plan}

theorem comparison_pays (go : D.Calls (fun q : R.Request t.rules => q.val.Reply) y)
    (S : Core t hd k) (available : Raised.Late.Available t (lateTable t) j)
    (send : H.Sends D y t.a) (he : F.Exact) (entry : H.Entry F)
    (scope : R.Raised F (Raised.Late.domain t) t.depth)
    (z : GeneratorCoset (v.cover.group × v.cover.group)) (f : R.ShortAnswers t.rules) :
    (comparison go S available send F he entry scope z).Pays f := by
  unfold comparison
  apply Branch.Fragment.Pays.price
  exact (F.lateStage he).solveExpanded_pays go z S.order S.models S.estimates entry scope
    available.permit hd send S.tables S.correct S.priced _ f

end Quartic
end GI.Faithful.Ordinary.Frame
