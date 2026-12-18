import GITheory.FPT.Classification
import GITheory.FPT.Local
import Isomorphism.First.Quartic.Ordinary.Comparisons.Meeting

/-!
# Exact child costs of late comparisons

Agreement tests have only short requests. If both tests succeed the
alignment call may visit a child. On a rejection its continuation
has no visits. These facts hold even for inconsistent short replies.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.RowSource

open GI.Simple GI.Height GI.Tasks GI.Bound GI.Faithful.Linked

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
    (f : R.ShortAnswers c)

theorem restoreAccepted_pays (l : A.Ready B u) (z : Answer l.packet.C.group) :
    (x.restoreAccepted go ord main estimates h A B ha hb entry scope grant hd send fee l z).Pays f := by
  cases z with
  | none => exact fun _ hy => (List.not_mem_nil hy).elim
  | some z =>
    unfold restoreAccepted
    apply Branch.Fragment.Pays.finish
    apply aligned_call_pays

theorem finalCall_pays (l : A.Ready B u) :
    (x.finalCall go ord main estimates h A B ha hb entry scope grant hd send T ht hp fee l).Pays f := by
  unfold finalCall
  apply Branch.Fragment.Pays.charge
  apply Branch.Fragment.pays_afterLocal
  exact x.restoreAccepted_pays go ord main estimates h A B ha hb entry scope grant hd send fee f l _

theorem afterSettled_pays (z : Option (A.Ready B u)) :
    (x.afterSettled go ord main estimates h A B ha hb entry scope grant hd send T ht hp fee z).Pays f := by
  cases z with
  | none => exact fun _ hy => (List.not_mem_nil hy).elim
  | some l =>
    exact x.finalCall_pays go ord main estimates h A B ha hb entry scope grant hd send T ht hp fee f l

theorem joinedComparison_pays (u : Perm (F.markCount true)) :
    (x.joinedComparison go ord main estimates h A B ha hb entry scope grant hd send T ht hp fee u).Pays f := by
  unfold joinedComparison
  apply Branch.Fragment.pays_afterLocal
  exact x.afterSettled_pays go ord main estimates h A B ha hb entry scope grant hd send T ht hp fee f _

end GI.Faithful.Ordinary.Frame.RowSource
