import GITheory.FPT.Classification
import GITheory.FPT.Local
import Isomorphism.First.Quartic.Aligned.Joined.Stabilize
import GIReduce.Bound.Height.Joined.Quartic.Expanded

/-!
# The final ordinary branch

A successful projected comparison provides a compact coset in the
common group. Only that case invokes the ordinary meeting subroutine.
The empty branch leaves the empty answer on the wire.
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

structure Terminal (u : Perm (F.markCount true)) : Prop where
  trial : ∀ l : A.Ready B u,
    (x.joinLate main estimates h A B ha hb).Correct l →
    let q := (x.commonTrial ord main estimates h B hb l.packet.C l.first l.second).solve
      ord scope grant.toBudget T
    ValidShort f q →
    b.Runs P.finalTrial ((data root A B u).ready l)
      (retained l.packet.C.host ((data root A B u).ready l) (q.run f)) (q.requests f) cost
  meeting : ∀ (l : A.Ready B u) (z : GeneratorCoset l.packet.C.group),
    (x.joinLate main estimates h A B ha hb).Correct l →
    z.solutions = l.packet.C.agreeing
      (x.commonCuts main estimates h B hb l.packet.C) l.first l.second →
    z.generators.length ≤ (F.degree + F.markCount true)^2 →
    let g := x.aligned_call go main estimates h B hb l.packet.C l.packet.right z l.second
      ord entry scope grant hd send fee
    ValidShort f g.body →
    b.Runs P.ordinary
      (Driver.frame ((data root A B u).ready l) ++ present l.packet.C.host z)
      (reply (A.covers B) (A.restorePair B l.packet.value u l.packet.inside (g.body.run f)))
      (g.body.requests f) cost

variable {go x ord main estimates h A B ha hb entry scope grant hd send T fee b root P f cost}
    (S : Terminal go x ord main estimates h A B ha hb entry scope grant hd send T fee
      b root P f cost u)
    (l : A.Ready B u) (hl : (x.joinLate main estimates h A B ha hb).Correct l)

include S hl in
theorem Terminal.restore (z : Answer l.packet.C.group)
    (hz : x.accepted main estimates h A B ha hb l z)
    (hw : Tables.Compact (F.degree+F.markCount true) z)
    (hv : ValidShort f (x.restoreAccepted go ord main estimates h A B ha hb
      entry scope grant hd send fee l z).body) :
    let q := (x.restoreAccepted go ord main estimates h A B ha hb
      entry scope grant hd send fee l z).body
    b.Runs (Pipeline.whenPresent P.ordinary)
      (retained l.packet.C.host ((data root A B u).ready l) z) (reply (A.covers B) (q.run f))
      (q.requests f) (3+cost) := by
  cases z with
  | none => exact ((b.skip [false]).no P.ordinary).le (by omega)
  | some z =>
    simp only [ValidShort,RowSource.restoreAccepted,Branch.Fragment.finish,
      Query.requests_bind,Query.requests,List.append_nil,Query.run_bind,Query.run] at hv ⊢
    exact ((S.meeting l z hl (hz hl) (hw z rfl) hv).yes (.basic .skip)).le (by omega)

include S hl in
theorem Terminal.agreement (ht : T.Correct) (hp : T.Priced)
    (hv : ValidShort f (x.finalCall go ord main estimates h A B ha hb
      entry scope grant hd send T ht hp fee l).body) :
    let q := (x.finalCall go ord main estimates h A B ha hb
      entry scope grant hd send T ht hp fee l).body
    b.Runs (.seq P.finalTrial (Pipeline.whenPresent P.ordinary)) ((data root A B u).ready l)
      (reply (A.covers B) (q.run f)) (q.requests f) (1+cost+(3+cost)) := by
  let z := x.commonTrial ord main estimates h B hb l.packet.C l.first l.second
  let test := z.solve ord scope grant.toBudget T
  let next := (x.restoreAccepted go ord main estimates h A B ha hb
    entry scope grant hd send fee l (test.run f)).body
  simp only [ValidShort,RowSource.finalCall,Branch.Fragment.charge,Branch.Fragment.afterLocal,
    Query.requests,Query.requests_bind,Query.run,Query.run_bind] at hv ⊢
  change ∀ y ∈ test.requests f ++ next.requests f, y.val.Good (f y) at hv
  have hv₁ : ValidShort f test := fun i hi => hv i (List.mem_append_left _ hi)
  have hv₂ : ValidShort f next := fun i hi => hv i (List.mem_append_right _ hi)
  exact (S.trial l hl hv₁).seq (S.restore l hl (test.run f)
    (fun hc => z.solve_exact ord scope grant.toBudget T f
      (x.ready_exact ord main estimates h A B ha hb l hc) ht hp hv₁)
    (z.short ord scope grant.toBudget T f) hv₂)

include S in
theorem Terminal.run (ht : T.Correct) (hp : T.Priced) (v : Option (A.Ready B u))
    (hc : (x.joinLate main estimates h A B ha hb).Concludes v)
    (hv : ValidShort f (x.afterSettled go ord main estimates h A B ha hb
      entry scope grant hd send T ht hp fee v).body) :
    let q := (x.afterSettled go ord main estimates h A B ha hb
      entry scope grant hd send T ht hp fee v).body
    b.Runs P.finish ((data root A B u).done v)
      (reply (A.covers B) (q.run f)) (q.requests f) (7+2*cost) := by
  cases v with
  | none =>
    exact ((b.skip [false]).no
      (.seq P.finalTrial (Pipeline.whenPresent P.ordinary))).le (by omega)
  | some l =>
    exact ((S.agreement l hc ht hp hv).yes (.basic .skip)).le (by omega)

end GI.Quartic.Joined
