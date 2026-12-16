import Isomorphism.First.Quartic.First.Replay.Compile

/-!
# Physical first pass with transcript replay

The local step function sees the actual compressed replies. It has no
suspension protocol or register ownership obligations beyond its own
single computation. The compiled first block emits exactly the plan's
requests, in order, even at operation exponent zero.
-/

namespace GI.Verify.QuarticFirst

open GI.RAM GI.Faithful GI.Quartic GI.Quartic.Large
open GI.Graph.FirstPlans.Alternative.Promoted (prefixSelector shortCompiler)
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval live)

variable {k d : ℕ} {c : Ordinary.Rules} {A : Solvers c} (R : Replay k A)
    (e : ℕ) (layers : Bound.Monomial)

theorem implementation :
    (R.shortBlock.first e layers).code =
      (Replay.block k R.code).substitute (.seq (.basic (skipUnary 0)) (shortCompiler.call k)) ∧
    R.shortBlock.A = (R.A+200)*4^(max 1 R.b) ∧
    R.shortBlock.b = 2*(max 1 R.b)+1 := ⟨rfl,rfl,rfl⟩

theorem emitted (hd : 5 ≤ d) (x : Faithful.Input d) (hs : 1 < x.degree)
    (hp : 2^(d^2) < x.degree+2) (f : Responses (Exact.parameters c e layers) x)
    (hf : ∀ j : First (Exact.parameters c e layers) x, j.val.Good (f j)) :
    let t := prefixSelector.choose hd x hs
    let q := (A d hd).expand _ t.frame (Ordinary.cut_exact t)
    let convert := Exact.convert (c := c) hd e layers t hs.le
    let g := Query.induced convert f
    let E := R.shortBlock.first e layers
    ∃ m, Eval (firstChannel k x f) E.code (live x.degree (FrameTable.Promotion.output t))
      (live x.degree (t.promote.encodeReply (q.run g)))
      ((q.requests g).flatMap fun z => (convert z).requests f) m ∧
      m ≤ E.A*(x.degree+2+d+(q.substitute convert).localCost f)^E.b := by
  have h := (R.shortBlock.first e layers).run d hd x hs hp f hf
  dsimp only [firstPlan,Exact.firstBody] at h
  rw [Query.run_substitute,Query.requests_substitute] at h
  exact h

theorem zero (W : ShortBlock k A) :
    (W.first 0 layers).code = W.code.substitute (.seq (.basic (skipUnary 0)) (shortCompiler.call k)) :=
  W.first_code _ _

#print axioms ShortBlock.strip
#print axioms ShortBlock.step
#print axioms ShortBlock.question_bound
#print axioms Replay.advance_run
#print axioms Replay.loop_run
#print axioms Replay.shortBlock
#print axioms implementation
#print axioms emitted
#print axioms zero

end GI.Verify.QuarticFirst
