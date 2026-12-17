import GITheory.FPT.Classification
import GITheory.FPT.Local
import Isomorphism.First.Quartic.Aligned.Joined.Terminal
import GIMachine.Quartic.Aligned.Joined.Rebuild

/-!
# The meeting subroutine returns only the common action

The raw subroutine may save the prior ready packet beside the
ordinary answer. A fixed decoder discharges assembly, translation,
and compression for every answer, with no further calls.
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

theorem meeting_compact (C : (x.presented true).Common) (hi : C.Inside B)
    (U V : GeneratorCoset C.group) :
    Tables.Compact (F.degree+F.markCount true)
      ((x.aligned_call go main estimates h B hb C hi U V ord entry scope grant hd send fee).body.run f) := by
  simp only [RowSource.aligned_call,RowSource.meeting,Branch.Fragment.finish,Query.run_bind,Query.run]
  exact (x.commonCuts main estimates h B hb C).merged_short U V C.host _

def restoreBlock (K : ℕ) (M : Block) (R : Rebuild) :=
  Block.seq M (.basic (R.code K))

variable {A B b root} {M : Block} {m : ℕ} (R' : Rebuild)

theorem restored_run (l : A.Ready B u) (z : GeneratorCoset l.packet.C.group)
    (run :
      let g := x.aligned_call go main estimates h B hb l.packet.C l.packet.right z l.second
        ord entry scope grant hd send fee
      b.Runs M (Driver.frame ((data root A B u).ready l) ++ present l.packet.C.host z)
        (joined root A B u l (g.body.run f)) (g.body.requests f) m) :
    let g := x.aligned_call go main estimates h B hb l.packet.C l.packet.right z l.second
      ord entry scope grant hd send fee
    b.Runs (restoreBlock K M R')
      (Driver.frame ((data root A B u).ready l) ++ present l.packet.C.host z)
      (reply (A.covers B) (A.restorePair B l.packet.value u l.packet.inside (g.body.run f)))
      (g.body.requests f) (1+m+rebuildCost root R' F.degree (F.markCount true)) := by
  have hq := meeting_compact go x ord main estimates h B hb entry scope grant hd send
    fee f l.packet.C l.packet.right z l.second
  have he := run.seq (b.basic (Rebuild.realize root A B u l _ R' K hq))
  rw [List.append_nil] at he
  exact he

end GI.Quartic.Joined
