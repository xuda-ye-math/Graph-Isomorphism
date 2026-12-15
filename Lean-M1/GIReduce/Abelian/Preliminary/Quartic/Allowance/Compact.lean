import GITheory.FPT.Ledger
import GIReduce.Abelian.Preliminary.Quartic.Allowance.Chart

/-!
# Guard proofs on traces with compact first and second replies

Compactness has no correctness precondition here. The rule therefore
applies when the next stage is requested after a malformed reply.
-/

noncomputable section

namespace GI.Abelian.Preliminary.Cover.Chart

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame GI.Tasks

universe u v

variable {H : Type} {Q I G : Type*} [Group H] [Group Q] [Group G]
    [DecidableEq H] {n : ℕ} (C : Chart H Q I n)
    (r : Request H) (M : Lifts C.top r.left) (q : H →* G) (gate : Prop)
    [DecidableEq I]
    {d : ℕ} {j : Internal d} {R : Frame j} {c : Rules}
    {B : Branch.{u,v,0}} {x : B.Node}
    {go : B.Calls (fun z : R.Request c => z.val.Reply) x}
    {m work calls : ℕ}

def pairedFrom
    (guard : Stage H H H → Prop)
    (matchStep : ∀ z, Branch.Fragment go (Tables.Answer H) (C.gated q gate (.matching z))
      (guard (.matching z)) 0 0 (work / 3) (calls / 3))
    (ordinary : ∀ z, Branch.Fragment go (Tables.Answer H) (C.gated q gate (.ordinary z))
      (guard (.ordinary z)) (GI.CFSG.Scale.ledger * m) 0 (work / 3) (calls / 3))
    (centers : ∀ z, Branch.Fragment go (Tables.Answer (H × H)) (C.gated q gate (.centers z))
      (guard (.centers z)) (GI.CFSG.Scale.ledger * m) 0 (work / 3) (calls / 3))
    (hm : ∀ z f, Tables.Compact n ((matchStep z).body.run f))
    (ho : ∀ z f, Tables.Compact n ((ordinary z).body.run f))
    (inside : ∀ f : ∀ s : Stage H H H, s.Reply,
      (∀ z, Tables.Compact n (f (.matching z))) →
      (∀ z, Tables.Compact n (f (.ordinary z))) →
      ∀ s ∈ (C.transcript r M).requests f, guard s) :
    C.pairedHandlers r M q gate go m work calls where
  guard := guard
  piece
    | .matching z => matchStep z
    | .ordinary z => ordinary z
    | .centers z => centers z
  inside f := inside _ (fun z => hm z f) (fun z => ho z f)

end GI.Abelian.Preliminary.Cover.Chart
