import Isomorphism.First.Quartic.Large.Second.Compile
import Isomorphism.First.Quartic.First.Replay.Compile

/-!
# Audit of the two exact blocks and the shared transcript program

Check the ordered call log and the actual stack code. Both passes
use the same replay program. The evaluator returns the precise reply
of the charged solver and restores the entire remaining state.
-/

namespace GI.Verification.QuarticSecondAudit

open GI.RAM GI.Quartic GI.Quartic.Large
open GI.Graph.FirstPlans.Alternative.Promoted (shortCompiler prefixSelector)

theorem request_log {p : Faithful.Parameters} {d : ℕ} (hd : 5 ≤ d)
    (S : Faithful.Projection d p.index) (x : Faithful.Input d) (i : First p x)
    (r : Request p i.val) (g : Replies p x) :
    let a := (S.solve (max i.val.measure r.val.measure) r.val.topQuestion
      (projection_allowed i.val r)).1
    (Whole.dispatch (p := p) hd S x i r).requests g =
      a.toList.map (fun z => relabel hd x i (child hd i.val r z)) := by
  intro a
  change (Whole.following hd x i r a).requests g = _
  cases a with
  | none => exact (Whole.rejected hd x i r g).1
  | some z => exact (Whole.forwarded hd x i r g z).1

variable {k : ℕ} {c : Faithful.Ordinary.Rules} (A : Solvers c) (P : Projections c)
    (R : Replay k A) (B : TopProgram k P) (e : ℕ) (layers : Bound.Monomial)
    (ha : ∀ d hd, (A d hd).Correct) (hp : ∀ d hd, (P d hd).Correct)
    (work : ∀ d hd, Exact.Priced (A d hd))
    (proj : ∀ d hd, ProjectionPriced (P d hd) layers) (b : ℕ)

theorem generated :
    let C := Replay.block k R.code
    let F := R.shortBlock.first e layers
    let T := R.shortBlock.second e layers hp B
    (exactIntersections A e layers P ha hp F T work proj b).program =
      Large.program k (blocks k
        (C.substitute (.seq (.basic (skipUnary 0)) (shortCompiler.call k)))
        (C.substitute (Whole.localCode k B.code))) := rfl

theorem observed (d : ℕ) (hd : 5 ≤ d) (x : Faithful.Input d) (s : State)
    (mode : s.reg 27 = [])
    (free : ∀ i, (1 ≤ i ∧ i ≤ 25) ∨ 26+(3+k) ≤ i → s.reg i = [])
    (degree : s.reg 26 = Codec.nat.put d) (input : s.reg 0 = x.payload.encode) :
    let F := R.shortBlock.first e layers
    let T := R.shortBlock.second e layers hp B
    let I := exactIntersections A e layers P ha hp F T work proj b
    let y := (Exact.services hd (prefixSelector.choose hd) (A d hd) e layers (P d hd)).solve hd b x
    let fuel := I.C * 2^(I.a*d^4) * (x.degree+2)^I.b
    x.Good y.answer ∧ ∃ n ≤ fuel, RAM.run fuel ⟨[I.program],s⟩ =
      some (n,s.set 0 (x.encodeReply y.answer)) := by
  intro F T I y fuel
  let S := exactServices A e layers P
  let E := exactAlgorithm A e layers P ha hp F T
  have correct : ∀ d hd, (S d hd).Correct := fun d hd =>
    Exact.correct hd (prefixSelector.choose hd) _ _ _ _ (ha d hd) (hp d hd)
  have priced : ∀ d hd, (S d hd).Priced := fun d hd =>
    Exact.priced hd (prefixSelector.choose hd) _ _ _ _ (work d hd) (proj d hd)
  obtain ⟨n,he,hn⟩ := exact_reply S E b correct priced d hd x s ⟨⟨mode,free⟩,degree⟩ input
  exact ⟨(S d hd).correct hd b (correct d hd) x,n,hn,he.halts.run_eq _ hn⟩

#print axioms GI.Quartic.Large.partition
#print axioms GI.Quartic.Large.combine
#print axioms GI.Quartic.Large.exactAlgorithm
#print axioms GI.Quartic.Large.exactIntersections
#print axioms GI.Quartic.Large.exact_reply
#print axioms Whole.normal
#print axioms Whole.dispatch_fee
#print axioms Whole.opening
#print axioms Whole.to_child
#print axioms Whole.from_child
#print axioms Whole.branch_run
#print axioms Whole.resolve_run
#print axioms ShortBlock.second
#print axioms ShortBlock.second_code
#print axioms request_log
#print axioms generated
#print axioms observed

end GI.Verification.QuarticSecondAudit
