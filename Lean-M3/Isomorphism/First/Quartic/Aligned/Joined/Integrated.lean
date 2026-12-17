import GITheory.FPT.Classification
import GITheory.FPT.Local
import Isomorphism.First.Quartic.Aligned.Joined.Assemble
import Isomorphism.First.Quartic.Aligned.Joined.Local

/-!
# Five raw blocks suffice for the physical expanded stage

A single family of fixed local programs works for every input, every
choice of ambient groups and every number of reserved registers. The
five raw routines handle one initial test, two side tests, one paired
test and one ordinary meeting. All other packet transformations and
the restart logic are supplied here.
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
    (tail : Bits) (f : R.ShortAnswers c) (cost : ℕ)

open GI.RAM.QuarticJoined.Diagonal

structure Raw where
  initial : Block
  first : Block
  second : Block
  paired : Block
  ordinary : Block

structure Controller where
  ops : Layout.Programs
  select : Router
  project : Acceptance
  restore : Rebuild

theorem controller_exists : Nonempty Controller := by
  obtain ⟨a⟩ := Layout.programs_exist
  obtain ⟨b⟩ := router_exists
  obtain ⟨c⟩ := acceptance_exists
  obtain ⟨d⟩ := rebuild_exists
  exact ⟨a,b,c,d⟩

variable (ops : Controller) (M : Raw)

def direct (K : ℕ) : Pipeline where
  initial := M.initial
  accept := ops.ops.initial.code K
  first := M.first
  second := M.second
  prepare := ops.ops.prepare.code K
  finalTrial := M.paired
  ordinary := M.ordinary

def wired (K : ℕ) :=
  complete K (direct ops M K) ops.project ops.restore

def machine (K : ℕ) := (wired ops M K).solve ops.select K

def cap :=
  max (localCost A B tail ops.ops)
    (terminalCost (headed A B tail) cost ops.project ops.restore F.degree (F.markCount true))

structure Tests (u : Perm (F.markCount true)) : Prop where
  initial :
    let q := (x.initialTrial ord A B u).solve ord scope grant.toBudget T
    ValidShort f q →
    b.Runs M.initial (headed A B tail)
      (retained (A.covers B) (headed A B tail) (q.run f)) (q.requests f) cost
  first : ∀ z : A.Packet B u,
    let q := (x.firstTrial ord main estimates h A B ha z).solve ord scope grant.toBudget T
    ValidShort f q →
    b.Runs M.first (packet (headed A B tail) A B u z)
      (leftWord A B u (headed A B tail) z (q.run f)) (q.requests f) cost
  second : ∀ (z : A.Packet B u) (l : Answer (A.Product B)),
    Tables.Compact ((F.degree+F.markCount true)+(F.degree+F.markCount true)) l →
    let q := (x.secondTrial ord main estimates h A B hb z).solve ord scope grant.toBudget T
    ValidShort f q →
    b.Runs M.second (leftWord A B u (headed A B tail) z l)
      (rightWord A B u (headed A B tail) z l (q.run f)) (q.requests f) cost

variable {go x ord main estimates h A B ha hb entry scope grant hd send T fee b tail f cost M}

theorem raw_components (ht : T.Correct) (hp : T.Priced)
    (tests : Tests x ord main estimates h A B ha hb scope grant T b tail f cost M u)
    (last : RawEnd go x ord main estimates h A B ha hb entry scope grant hd send T fee
      b (headed A B tail) (direct ops M K) f cost u) :
    Components go x ord main estimates h A B ha hb entry scope grant hd send T fee
      b (headed A B tail) (wired ops M K) f (cap x A B tail cost ops) u := by
  let P := direct ops M K
  have h₁ : localCost A B tail ops.ops ≤ cap x A B tail cost ops := le_max_left _ _
  have h₂ : terminalCost (headed A B tail) cost ops.project ops.restore
      F.degree (F.markCount true) ≤ cap x A B tail cost ops := le_max_right _ _
  have hc : cost ≤ cap x A B tail cost ops := by
    unfold terminalCost at h₂
    omega
  refine last.components ops.project ops.restore ?_ ?_ h₂
  · exact normalize A B u b tail P ops.ops (x.initialTrial ord A B u)
      ord scope grant.toBudget T f _ h₁ (fun hv => (tests.initial hv).le hc)
  exact ⟨fun z hv => (tests.first z hv).le hc,fun z l hl hv => (tests.second z l hl hv).le hc,
    prepare A B u tail P ops.ops (x.firstTrial ord main estimates h A B ha)
      (x.secondTrial ord main estimates h A B hb) ord scope grant.toBudget T f _
      (x.joinLate main estimates h A B ha hb) K
      (x.firstTrial_exact ord main estimates h A B ha hb)
      (x.secondTrial_exact ord main estimates h A B ha hb) ht hp h₁⟩

end GI.Quartic.Joined
