import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import Isomorphism.First.Caller.Raw

/-!
# The registered theorem with uncompressed wreath queries

The raw table program sees the three original generator lists. The
callee receives its packet in slot zero and replaces only that slot.
This check exposes the required scratch registers and the charge for
each occurrence in the request list. The program and constants are
chosen before all input orders, degree bounds and row presentations.
-/

namespace GI.Verification.RawAssemblyAudit

open GI.RAM GI.Graph.FirstPlans GI.Faithful GI.Bound
open GI.Graph.FirstPlans.Alternative.Candidate

variable (c : Ordinary.Rules) (r : Tables.Rates) (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Exact.Registered c d hd (h.aut (d := d)).order)
    (correct : ∀ d (hd : 5 ≤ d) (j : Internal d) (F : Ordinary.Frame j)
      (R : F.Register) (hr : ∀ i k, F.lift i k = R.lift i k) (hex : F.Exact)
      (blocked : Ordinary.Matching.Blocked F hd c (h.aut (d := d)).order)
      (g : ∀ z : F.Request c, z.val.Reply),
        let q := (ordinary d hd).expand j F R hr hex blocked
        (∀ z ∈ q.requests g, z.val.Good (g z)) → j.Good (q.run g))
    (priced : ∀ d (hd : 5 ≤ d) (j : Internal d) (F : Ordinary.Frame j)
      (R : F.Register) (hr : ∀ i k, F.lift i k = R.lift i k) (hex : F.Exact)
      (blocked : Ordinary.Matching.Blocked F hd c (h.aut (d := d)).order)
      (g : ∀ z : F.Request c, z.val.Reply),
        Query.Within (fun z => z.val.measure) g ((ordinary d hd).expand j F R hr hex blocked)
          (c.prices.limits (Scales.mk d) j.measure))
    (k : ℕ)

theorem expanded (table : Block) (A b : ℕ)
    (kernel : let rates := Ordinary.Matching.rates r modelExponent
      ∀ d (hd : 5 ≤ d) (w : Graph.Payload) (hg : GammaHat d w.baseGroup)
      (hf : w.FaithfulFirst) (f : ∀ q : w.FirstTask hg hf rates, q.val.Reply),
      let m := fun q : w.FirstTask hg hf rates =>
        q.val.problem.q + q.val.problem.q * (w.p + q.val.extra.degree)
      let group := fun q : w.FirstTask hg hf rates =>
        q.val.problem.group (Tables.addAuxiliary (w.firstBase hg hf) q.val.extra)
      (∀ q, (GeneratorCoset.interpret (f q)).solutions =
          q.val.problem.left.solutions ∩ q.val.problem.right.solutions ∧
        ∀ z, f q = some z → z.generators.length ≤ (m q)^2) →
      let D := (frameTables r h d hd).expand (w.firstBase hg hf) (w.firstTable hg hf)
      let bits := ((w.firstTable hg hf).packet (w.firstBase hg hf)).encode
      let port := fun (q : w.FirstTask hg hf rates) (s t : State) =>
        let S := group q
        let left := q.val.problem.left.project S.action
        let right := q.val.problem.right.project S.action
        ((s.reg 27 = [] ∧ ∀ i, (1 ≤ i ∧ i ≤ 25) ∨ 26 + (3+k) ≤ i → s.reg i = []) ∧
          s.reg 26 = Codec.nat.put d) ∧
        s.reg 0 = Codec.nat.put (m q) ++
          ((Codec.permutation (m q)).list.put (S.gens.map S.action) ++
           ((Faithful.Payload.cosetCodec (m q)).put left ++
            (Faithful.Payload.cosetCodec (m q)).put right)) ∧
        t = s.set 0 ((Faithful.Payload.cosetCodec (m q)).option.put
          ((f q).map (GeneratorCoset.project S.action)))
      let volume := fun q : w.FirstTask hg hf rates =>
        let S := group q
        16 + m q + (S.gens.map S.action).length +
          (q.val.problem.left.project S.action).generators.length +
          (q.val.problem.right.project S.action).generators.length
      ∃ ys : List (Equiv.Perm (Fin w.p)), ys.Perm ((w.ambient (D.run f)).map Prod.fst) ∧
        ∀ s, ((∀ i, (1 ≤ i ∧ i ≤ 28 ∧ i ≠ 26) ∨ 70 ≤ i → s.reg i = []) ∧
          s.reg 26 = Codec.nat.put d) → s.reg 0 = bits →
          ∃ n, Block.Eval port table s (s.set 0 ((Codec.permutation w.p).list.put ys))
            n (D.requests f) ∧
            n ≤ A * (bits.length + 2 + d + D.localCost f + ((D.requests f).map volume).sum)^b)
    (large : Driver.Code) (B v : ℕ)
    (intervals : let M := registeredStrategy c r h ordinary correct priced
      ∀ d (hd : 5 ≤ d) (x : Faithful.Input d)
        (hs : 1 < x.degree) (hp : 2^(Nat.clog 2 (d+2))^2 < x.degree+2)
        (g : ∀ y : Proposal M.params x, y.val.Reply), (∀ y : Proposal M.params x, y.val.Good (g y)) →
        let q := (M.services d hd).passes.stage.expand x hs hp
        ∃ n, Dialogue k large x g q (.start x.payload.encode) n ∧
          n ≤ B * (x.degree + 2 + d + q.localCost g)^v) :
    ∃ (p : Program) (C u e : ℕ), 0 < C ∧
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        (∀ i, (G.neighborSet i).ncard ≤ d) → (∀ i, (H.neighborSet i).ncard ≤ d) →
        (∃ a b : Fin n → List (Fin n),
          (∀ i, (a i).Nodup ∧ ∀ j, j ∈ a i ↔ G.Adj i j) ∧
          (∀ i, (b i).Nodup ∧ ∀ j, j ∈ b i ↔ H.Adj i j) ∧
          input = Codec.nat.put n ++ (Codec.rowPair n).put (a,b)) →
        ∃ ans : Option (Equiv.Perm (Fin n)), ∃ ticks final,
          (match ans with
           | none => ¬ Nonempty (G ≃g H)
           | some σ => ∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j)) ∧
          Halts ⟨[p], State.initial input⟩ ticks final ∧
          final.reg 1 = (Codec.answer n).put ans ∧
          input.length + ticks + ((Codec.answer n).put ans).length ≤
            C * 2^(u*d*(1+Nat.log 2 (1+Nat.log 2 (d+4)))) * (n+2)^e := by
  obtain ⟨p,C,u,e,pos,ok⟩ := main_of_models_and_raw c r h ordinary correct priced
    (k := k) ⟨table,A,b,kernel⟩ ⟨large,B,v,intervals⟩
  refine ⟨p,C,u,e,pos,?_⟩
  intro n d G H input hG hH enc
  obtain ⟨ans,good,ticks,final,run,out,price⟩ := answers_iff.mp (ok n d G H input hG hH enc)
  exact ⟨ans,ticks,final,by cases ans <;> exact good,run,out,price⟩

theorem budget (K : Frame.Resolve.RawKernel 40 k (frameTables r h))
    (E : Alternative.Candidate.Expansion k (registeredStrategy c r h ordinary correct priced)) :
    let I := Frame.Kernel.service (M := registeredStrategy c r h ordinary correct priced)
      K.actual le_rfl E r.operation
    let A := Graph.Rooted.coefficient (deg := 40) le_rfl
    let b := Graph.Rooted.exponent (deg := 40) le_rfl
    ∀ n d (G H : SimpleGraph (Fin n)) (word : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H word →
      ∃ ans : Option (Equiv.Perm (Fin n)), ∃ ticks final,
        Correct G H ans ∧ Halts ⟨[rawProgram k K.code E.body],State.initial word⟩ ticks final ∧
        final.reg 1 = (Codec.answer n).put ans ∧
        word.length + ticks + ((Codec.answer n).put ans).length ≤
          ((4865+A + 12*I.C*409602^I.b)*2^(I.a*5*loglogUp 5)+9) *
            2^(I.a*d*(1+Nat.log 2 (1+Nat.log 2 (d+4)))) * (n+2)^max (max 8 (b+2)) (2+12*I.b) := by
  intro I A b n d G H word hG hH enc
  obtain ⟨ans,ok,ticks,final,run,out,price⟩ := answers_iff.mp
    (rawProgram_bound c r h ordinary correct priced K E n d G H word hG hH enc)
  exact ⟨ans,ticks,final,ok,run,out,price⟩

#print axioms GI.rawProgram_bound
#print axioms GI.main_of_models_and_raw
#print axioms expanded
#print axioms budget

end GI.Verification.RawAssemblyAudit
