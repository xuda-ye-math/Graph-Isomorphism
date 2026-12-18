import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import Isomorphism.Rooted.Registered

/-!
# Checks for the assembled graph controller

The first two statements start from the actual input registers and
quantify over arbitrary compressed services. The registered check
below unfolds both remaining code obligations and the halting budget.
The choice of register 40 is made before the graph order and degree.
-/

namespace GI.Verification.RootedAudit

open Graph Graph.Search RAM

theorem pair :
    ∃ (p : Block) (A k : ℕ),
      ∀ {n : ℕ} (G H : SimpleGraph (Fin n)) (r t : Rows n), Presents r G → Presents t H →
      ∀ (a b : Fin n), componentSize r a = componentSize t b → score r a = score t b →
      ∀ (saved : Bits) (f : StringSolver (internalDegree r t)), Compressed f →
      ∃ (answer : Option (Graph.Rooted.Map G H a b)), ∃ work qs,
        Block.Eval ((Graph.Rooted.channel 40 le_rfl).port f) p (Graph.Rooted.entry 40 r t saved a b)
          ((Graph.Rooted.entry 40 r t saved a b).set 0 (Graph.Rooted.wire answer)) work qs ∧
        (answer = none ↔ ¬ Nonempty (Graph.Rooted.Map G H a b)) ∧
        qs.length = 3 * componentSize r a ∧
        (∀ q ∈ qs, Nat.card q.P ≤ score r a + score r a ∧
          Nat.card q.X ≤ (score r a + score r a) * (score r a + score r a) ∧
          q.generators.elems.length ≤ (score r a + score r a) * (score r a + score r a) +
            (score r a + score r a) * (score r a + score r a) ∧
          ∀ x, q.string x ≤ score r a + score r a) ∧ work ≤ A*(n+2)^k := by
  let E := Graph.Rooted.engine (deg := 40) le_rfl
  obtain ⟨A,k,bound⟩ := E.totalFee_bound
  refine ⟨E.body,A,k,?_⟩
  intro n G H r t hr ht a b size peak saved f hf
  obtain ⟨out,qs,⟨work,exec,cost⟩,correct,count,fit⟩ :=
    E.run le_rfl hr ht (Graph.Rooted.Pair.trial hr ht size peak) saved hf
  exact ⟨out,work,qs,exec,correct,count,
    fun q h => ⟨(fit q h).degree,(fit q h).positions,(fit q h).listLength,(fit q h).color⟩,
    cost.trans (bound n)⟩

theorem graph :
    ∃ (p : Block) (A k : ℕ),
      ∀ {n : ℕ} (G H : SimpleGraph (Fin n)) (r t : Rows n), Presents r G → Presents t H →
      ∀ f : StringSolver (internalDegree r t), Compressed f →
        ∃ final work qs answer,
          Block.Eval ((Graph.Rooted.channel 40 le_rfl).port f) p
            (State.initial (encodeInput r t)) final work qs ∧
          Correct G H answer ∧ final.reg 1 = (Codec.answer n).put answer ∧
          qs.length ≤ 3*n^2 ∧
          (∀ q ∈ qs, q.payload.encode.length ≤ 409600*(n+2)^12 ∧
            (replyBits q (f q)).length ≤ 409600*(n+2)^12) ∧
          (encodeInput r t).length + work + (final.reg 1).length ≤ A*(n+2)^k :=
  ⟨(Graph.Rooted.controller (deg := 40) le_rfl).code,
    4865+Graph.Rooted.coefficient (deg := 40) le_rfl,
    max 8 (Graph.Rooted.exponent (deg := 40) le_rfl+2),
    fun _ _ _ _ hr ht _ hf => Graph.Rooted.trace le_rfl hr ht hf⟩

open GI.Graph.FirstPlans GI.Faithful

variable (c : Ordinary.Rules) (r : Tables.Rates) (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Exact.Registered c d hd (h.aut (d := d)).order)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced) {k : ℕ}

theorem budget (K : Frame.Kernel 40 k (frameTables r h))
    (E : Alternative.Candidate.Expansion k (registeredStrategy c r h ordinary correct priced)) :
    let I := Frame.Kernel.service (M := registeredStrategy c r h ordinary correct priced)
      K le_rfl E r.operation
    let A := Graph.Rooted.coefficient (deg := 40) le_rfl
    let b := Graph.Rooted.exponent (deg := 40) le_rfl
    ∀ n d (G H : SimpleGraph (Fin n)) (word : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H word →
      ∃ (ans : Option (Equiv.Perm (Fin n))), ∃ ticks final,
        Correct G H ans ∧ Halts ⟨[kernelProgram k K.code E.body],State.initial word⟩ ticks final ∧
        final.reg 1 = (Codec.answer n).put ans ∧
        word.length + ticks + ((Codec.answer n).put ans).length ≤
          ((4865+A + 12*I.C*409602^I.b)*2^(I.a*5*loglogUp 5)+9) *
            2^(I.a*d*(1+Nat.log 2 (1+Nat.log 2 (d+4)))) * (n+2)^max (max 8 (b+2)) (2+12*I.b) := by
  intro I A b n d G H word hG hH enc
  obtain ⟨ans,ok,ticks,final,run,out,price⟩ := answers_iff.mp
    (kernelProgram_bound c r h ordinary correct priced K E n d G H word hG hH enc)
  exact ⟨ans,ticks,final,ok,run,out,price⟩

open GI.Graph.FirstPlans.Alternative.Candidate

theorem expanded (core : Block) (A b : ℕ)
    (kernel : ∀ d (hd : 5 ≤ d) (w : Graph.Payload) (hg : GammaHat d w.baseGroup)
      (hf : w.FaithfulFirst) (g : FirstPlans.Answers d), FirstPlans.Valid g →
      let D := w.firstPlan hg hf (frameTables r h d hd)
      let bits := ((w.firstTable hg hf).packet (w.firstBase hg hf)).encode
      ∃ ys : List (Equiv.Perm (Fin w.p)), ys.Perm ((w.ambient (D.run g)).map Prod.fst) ∧
        ∀ s, ((∀ i, (1 ≤ i ∧ i ≤ 28 ∧ i ≠ 26) ∨ 70 ≤ i → s.reg i = []) ∧
          s.reg 26 = Codec.nat.put d) → s.reg 0 = bits →
          ∃ n, Block.Eval (FirstPlans.port (Alternative.Direct.inner k) g) core s
            (s.set 0 ((Codec.permutation w.p).list.put ys)) n (D.requests g) ∧
            n ≤ A * (bits.length + 2 + d + D.localCost g)^b)
    (large : Driver.Code) (B v : ℕ)
    (intervals : let M := registeredStrategy c r h ordinary correct priced
      ∀ d (hd : 5 ≤ d) (x : Faithful.Input d)
        (hs : 1 < x.degree) (hp : 2^(Nat.clog 2 (d+2))^2 < x.degree+2)
        (g : Replies M.params x), (∀ y : Proposal M.params x, y.val.Good (g y)) →
        let q := (M.services d hd).passes.stage.expand x hs hp
        ∃ n, Dialogue k large x g q (.start x.payload.encode) n ∧
          n ≤ B * (x.degree + 2 + d + q.localCost g)^v) :
    ∃ (p : Program) (C u e : ℕ), 0 < C ∧
      ∀ n d (G H : SimpleGraph (Fin n)) (word : Bits),
        (∀ i, (G.neighborSet i).ncard ≤ d) → (∀ i, (H.neighborSet i).ncard ≤ d) →
        GraphEncoding G H word →
        ∃ answer, Correct G H answer ∧ RunsIn p word ((Codec.answer n).put answer)
          (C * 2^(u*d*(1+Nat.log 2 (1+Nat.log 2 (d+4)))) * (n+2)^e) := by
  obtain ⟨p,C,u,e,pos,ok⟩ := main_of_models_and_kernel c r h ordinary correct priced
    (k := k) ⟨core,A,b,kernel⟩ ⟨large,B,v,intervals⟩
  exact ⟨p,C,u,e,pos,fun n d G H word hG hH enc => answers_iff.mp (ok n d G H word hG hH enc)⟩

#print axioms Graph.Rooted.Domain.Shows.index
#print axioms Graph.Rooted.Picture.Represents.generators
#print axioms Graph.Rooted.Picture.Represents.equal_exact
#print axioms Graph.Rooted.Picture.Represents.color_exact
#print axioms Graph.Rooted.Picture.Represents.edge_exact
#print axioms Graph.Rooted.Picture.Represents.Valid.round
#print axioms Graph.Rooted.Pair.initial_valid
#print axioms Graph.Rooted.Pair.finish_correct
#print axioms Graph.Rooted.Engine.run
#print axioms Graph.Rooted.solved
#print axioms Graph.Rooted.controller
#print axioms Graph.Rooted.trace
#print axioms Graph.Rooted.linked
#print axioms Graph.Rooted.uniform
#print axioms pair
#print axioms graph
#print axioms GI.kernelProgram_bound
#print axioms GI.main_of_models_and_kernel
#print axioms budget
#print axioms expanded

end GI.Verification.RootedAudit
