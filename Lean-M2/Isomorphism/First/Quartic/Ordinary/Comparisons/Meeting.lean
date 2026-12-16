import GITheory.FPT.Classification
import GITheory.FPT.Local
import Isomorphism.First.Quartic.Ordinary.Comparisons.Payments

/-!
# The common meeting pays for its only possible child
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.RowSource

open GI.Simple GI.Height GI.Tasks GI.Bound GI.Faithful.Linked

universe n i

variable {d a e : ℕ} {j u v : Internal d} {F : Frame j} {H : Frame u} {R : Frame v}
    {p : Monomial} {r : Tables.Rates} {c : Rules}
    {D : Branch.{n,i,0}} {y : D.Node}
    (go : D.Calls (fun z : R.Request c => z.val.Reply) y)
    (x : F.RowSource) (C : (x.presented true).Common)
    (T : C.presented.Cuts) (A B : GeneratorCoset C.group)
    (ord : ExceptionalOrder.{0} d a)
    (models : GI.CFSG.Factors) (h : x.Contains true)
    (hp : T.Cheap F.taskPotential) (entry : H.Entry F)
    (scope : R.Raised F p e) (grant : Raised.Grant a p e r c v)
    (hd : 5 ≤ d) (send : H.Sends D y a) (fee : ℕ) (f : R.ShortAnswers c)

theorem meeting_call_pays :
    (x.meeting_call go C T A B ord models h hp entry scope grant hd send).Pays f := by
  unfold meeting_call
  apply Branch.Fragment.Pays.adapt
  apply Branch.Fragment.Pays.price
  exact Raised.route_pays go scope grant (T.frame A B) hd (x.meeting_top C T A B)
    (x.meeting_size C T A B ord) (fun hn => send (T.frame A B)
      (x.meeting_edge C T A B ord models h hp entry ((T.frame A B).unfinished_mass hd hn))) f

theorem meeting_pays :
    (x.meeting go C T A B ord models h hp entry scope grant hd send fee).Pays f := by
  unfold meeting
  apply Branch.Fragment.Pays.finish
  exact x.meeting_call_pays go C T A B ord models h hp entry scope grant hd send f

variable (outer : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (L : (x.presented true).Side) (hl : x.Aligned true L) (hi : C.Inside L)

theorem aligned_call_pays :
    (x.aligned_call go models outer h L hl C hi A B ord entry scope grant hd send fee).Pays f :=
  x.meeting_pays go C (x.commonCuts models outer h L hl C) A B ord models h
    (x.common_cheap models outer h L hl C hi) entry scope grant hd send fee f

end GI.Faithful.Ordinary.Frame.RowSource
