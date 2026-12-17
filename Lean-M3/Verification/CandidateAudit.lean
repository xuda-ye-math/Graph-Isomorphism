import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import Isomorphism.First.Alternative.Candidate.Registered

/-!
# Independent checks for compiled candidate routing

Check the literal comparison, the disjoint private registers and
the public program including its order-zero branch. The large-node
assumption has no recursive calls, thresholds or proposal tests.
-/

namespace GI.Verification.CandidateAudit

open GI.RAM GI.Faithful GI.Graph.FirstPlans
open GI.Graph.FirstPlans.Alternative
open GI.Graph.FirstPlans.Alternative.Candidate

theorem comparison (k n v N : ℕ) (w saved : Bits) {yes no : Program} {s t : State} {m : ℕ}
    (hn : n+1 ≤ N) (hv : v+1 ≤ N)
    (hx : s.reg (29+k) = Codec.nat.put n ++ saved) (hy : s.reg 0 = Codec.nat.put v ++ w)
    (hs : ∀ i, 1 ≤ i → i ≤ 25 → s.reg i = [])
    (exec : RunsTo (if v*v*v*v ≤ n*n*n then yes else no) s t m) :
    RunsTo (WindowGuard.test k yes no) s t (236*N^4 + m) := by
  apply WindowGuard.test_run k n v N w saved hn hv hx hy hs
  simpa only [pow_succ, pow_zero, one_mul] using exec

theorem registers_exist (k d : ℕ) (word tail : Bits) (privateWords : ℕ → Bits) (mem : Bits → Bool) :
    ∃ s : State, s.reg 0 = word ∧ s.reg 26 = Codec.nat.put d ∧ s.reg 27 = [] ∧
      s.reg 28 = tail ∧ s.mem = mem ∧
      (∀ i, 29 ≤ i → i < 29+k → s.reg i = privateWords i) ∧
      s.reg (29+k) = [] ∧ s.reg (30+k) = [] ∧
      (∀ i, (1 ≤ i ∧ i ≤ 25) ∨ 26+(5+k) ≤ i → s.reg i = []) := by
  obtain ⟨hs, hw, ht, hm, hp⟩ := prepared k d word tail privateWords mem
  have he := clean _ hs
  exact ⟨_,hw,hs.2,hs.1.1,ht,hm,hp,he.1,he.2,fun i h => hs.1.2 i (by omega)⟩

theorem price {M : Graph.Strategy} {k : ℕ} (E : Expansion k M) {ctx : Graph.Interface}
    (caller : Caller ctx (Alternative.Direct.inner k) M.tables) (e : ℕ) :
    let a := 5 + (244 + RAM.Window.directFactor (5+k))*E.A
    let t := max caller.k (max 120 ((120+E.b)+(120+E.b)) + 1 + 8 * M.params.branch + 1)
    let w := work M.rates (intersectionWork M e)
    let I := E.payload e caller
    I.C = (caller.A + (206 + (33*a+20)*a + RAM.Window.directFactor (3+k) + 11)) * 3^t ∧
      I.a = (w.param+1)*t ∧ I.b = (4*w.size+1)*t :=
  E.payload_price e caller

theorem expanded (c : Ordinary.Rules) (r : Tables.Rates) (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Exact.Registered c d hd (h.aut (d := d)).order)
    (correct : ∀ d hd, (ordinary d hd).Correct) (priced : ∀ d hd, (ordinary d hd).Priced)
    {ctx : Graph.Interface} (controller : Graph.Controller ctx) (k : ℕ)
    (caller : Caller ctx (Alternative.Direct.inner k) (frameTables r h))
    (body : RAM.Driver.Code) (A b : ℕ)
    (large : let M := registeredStrategy c r h ordinary correct priced
      ∀ d (hd : 5 ≤ d) (x : Faithful.Input d)
        (hs : 1 < x.degree) (hp : 2^(Nat.clog 2 (d+2))^2 < x.degree + 2)
        (g : Replies M.params x),
        (∀ y : Proposal M.params x, y.val.Good (g y)) →
        let q := (M.services d hd).passes.stage.expand x hs hp
        ∃ n, Dialogue k body x g q (.start x.payload.encode) n ∧
          n ≤ A * (x.degree + 2 + d + q.localCost g)^b) :
    let P := RAM.withEmpty (controller.code.link (caller.code.link
      (RAM.Driver.program Alternative.Direct.registers
        (Alternative.Direct.dispatch k ((buffer k).compile (resolved k body))))))
    ∃ C u v : ℕ, 0 < C ∧ ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      ∃ ans, Correct G H ans ∧ RunsIn P input ((Codec.answer n).put ans)
        (C * 2 ^ (u*d*(1 + Nat.log 2 (1 + Nat.log 2 (d+4)))) * (n+2)^v) := by
  let M := registeredStrategy c r h ordinary correct priced
  let E : Expansion k M := ⟨body,A,b,large⟩
  let I := E.payload r.operation caller
  let B := GraphCost.combinedC controller.A I.C I.b
  refine ⟨B * 2^(I.a*5*loglogUp 5) + 9, I.a,
    GraphCost.combinedExponent controller.k I.b, Nat.succ_pos _, ?_⟩
  intro n d G H input hG hH hw
  exact answers_iff.mp (E.public_program r.operation caller controller n d G H input hG hH hw)

#print axioms comparison
#print axioms registers_exist
#print axioms price
#print axioms Candidate.rejected
#print axioms Candidate.Prefix.reject
#print axioms Candidate.Dialogue.compile
#print axioms Candidate.expansion
#print axioms Candidate.Expansion.large
#print axioms Candidate.Expansion.public_program
#print axioms GI.main_of_models_and_candidateStack
#print axioms expanded

end GI.Verification.CandidateAudit
