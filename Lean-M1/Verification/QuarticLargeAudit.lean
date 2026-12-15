import Isomorphism.First.Quartic.Large.Stack

/-!
# Audit of the quartic stack service

Check the exact finite program supplied to the caller, its coefficients
and the result of the literal evaluator. The initial stack, reserved
registers and memory are arbitrary, and only slot zero may change.
-/

namespace GI.Verification.QuarticLargeAudit

open GI.RAM GI.Quartic GI.Quartic.Large
open GI.Graph.FirstPlans.Alternative.Direct (registers)
open GI.Graph.FirstPlans.Alternative.Candidate (buffer)
open GI.Graph.FirstPlans.Alternative.Candidate.Source (lower factor)

variable {p : Faithful.Parameters} {k : ℕ} {S : ∀ d, 5 ≤ d → Expansion p d}
    (E : Algorithm k S) (e : ℕ)
    (correct : ∀ d hd, (S d hd).Correct)
    (priced : ∀ d hd, (S d hd).Priced)

theorem generated :
    (E.intersections e correct priced).program =
      RAM.Driver.program registers (QuarticGuard.dispatch (QuarticDirect.finish k)
        ((buffer k).compile (QuarticDirect.resolved k (lower k E.code)))) := rfl

theorem coefficients :
    let A := factor E.code * E.A + 20*(E.A+1)
    let U := 5 + (244 + QuarticWindow.directFactor (5+k))*A
    let b := 120 + (E.b+1)
    (E.stack e).A = 206 + (33*U+20)*U + QuarticWindow.directFactor (3+k) ∧
      (E.stack e).k = max 120 (b+b) :=
  ⟨rfl,rfl⟩

include correct priced in
theorem restored (d : ℕ) (hd : 5 ≤ d) :
    let K := E.stack e
    let t := K.k + 1 + 8*p.branch
    ∃ g : ∀ x : Faithful.Input d, x.Reply, (∀ x : Faithful.Input d, x.Good (g x)) ∧
      ∀ (x : Faithful.Input d) (s : State),
        s.reg 27 = [] →
        (∀ i, (1 ≤ i ∧ i ≤ 25) ∨ 26+(3+k) ≤ i → s.reg i = []) →
        s.reg 26 = Codec.nat.put d → s.reg 0 = x.payload.encode →
        let fuel := ((K.A+11)*3^t)*2^(((GI.Quartic.power p e + 1)*t)*d^4)*
          (x.degree+2)^((p.b+1)*t)
        ∃ m ≤ fuel, RAM.run fuel ⟨[Large.program k E.code],s⟩ =
          some (m,s.set 0 (x.encodeReply (g x))) := by
  obtain ⟨g,hg,run⟩ := E.execute e correct priced d hd
  refine ⟨g,hg,?_⟩
  intro x s hm hs h26 hw
  obtain ⟨m,he,hc⟩ := run x s _ ⟨⟨⟨hm,hs⟩,h26⟩,hw,rfl⟩
  exact ⟨m,hc,he.halts.run_eq _ hc⟩

#print axioms GI.Quartic.Large.degree_paid
#print axioms GI.Quartic.Large.Prefix.reject
#print axioms GI.Quartic.Large.dialogue
#print axioms GI.Quartic.Large.Algorithm.dialogues
#print axioms GI.Quartic.Large.Dialogue.compile
#print axioms GI.Quartic.Large.Dialogues.pack
#print axioms GI.Quartic.Large.Dialogues.stack
#print axioms GI.Quartic.Large.execute
#print axioms GI.Quartic.Large.Algorithm.execute
#print axioms GI.Quartic.Large.Algorithm.intersections
#print axioms generated
#print axioms coefficients
#print axioms restored

end GI.Verification.QuarticLargeAudit
