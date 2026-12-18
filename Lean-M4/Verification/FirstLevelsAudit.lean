import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import Isomorphism.First.Caller.Orbit.Levels

/-!
# Independent check of the remaining synchronous obligations

The program in the conclusion is fixed before the instance. The two
block premises spell out the ports, the ordered traces and the local
charges. All input words presenting the same two graphs are covered.
-/

namespace GI.Verification.FirstLevelsAudit

open GI.RAM GI.Graph GI.Graph.FirstPlans GI.Graph.FirstPlans.Frame
open GI.Graph.FirstPlans.Alternative.Candidate
open GI.Graph.FirstPlans.Alternative.Candidate.Source
open GI.Tables

variable (c : Faithful.Ordinary.Rules) (r : Rates) (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d), Faithful.Ordinary.Exact.Registered c d hd
      (h.aut (d := d)).order)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)
    {k : ℕ} (hk : 45 ≤ k)
    (levels large : Block) (A b F e : ℕ)

def HierarchyRun (k : ℕ) (levels : Block) (A b : ℕ) : Prop :=
  ∀ d (hd : 5 ≤ d) (w : Graph.Payload) (hw : GammaHat d w.baseGroup)
    (hf : w.FaithfulFirst) (f : w.FirstReplies hw hf (Fixed.Prefix.finalRates r modelExponent)),
    (∀ q : w.FirstTask hw hf (Fixed.Prefix.finalRates r modelExponent),
      q.val.Good w.p (f q)) →
    ∀ i : Fin (w.firstTable hw hf).rows,
    let t := w.firstTable hw hf
    let R := w.firstBase hw hf
    let D := ((frameServices r h) d hd).orbitCalls ((by decide : 1 ≤ 5).trans hd) R t i
    let u := (t.packet R).encode
    ∀ s, (localPort 44).prepared d s → s.reg 70 = u →
      s.reg 0 = (Orbits.compressed w hw hf i).encode →
      ∃ j, Block.Eval (Resolve.rawPort k w hw hf f) levels s
        (s.set 0 (Orbits.wire w hw hf (shrink R (D.run f)))) j (D.requests f) ∧
        j ≤ A * (u.length+2+d+D.localCost f+
          ((D.requests f).map (Resolve.volume w hw hf)).sum)^b

def LargeRun (M : Strategy) (k : ℕ) (large : Block) (F e : ℕ) : Prop :=
  ∀ d (hd : 5 ≤ d) (x : Faithful.Input d) (hs : 1 < x.degree)
      (hp : (Scales.mk d).P < x.degree + 2) (g : Replies M.params x),
    (∀ y : Proposal M.params x, y.val.Good (g y)) →
    let q := (M.services d hd).passes.stage.expand x hs hp
    ∃ j, Eval (channel k x g) large (live x.degree x.payload.encode)
      (live x.degree (x.encodeReply (q.run g))) (q.requests g) j ∧
      j ≤ F * (x.degree + 2 + d + q.localCost g)^e

include hk in
theorem fixed_program (L : HierarchyRun r h k levels A b)
    (S : LargeRun (registeredStrategy c r h ordinary correct priced) k large F e) :
    ∃ C a t : ℕ, 0 < C ∧
      ∀ n d (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        ∃ ans, Correct G H ans ∧ RunsIn (levelsProgram k levels large) input
          ((Codec.answer n).put ans)
          (C * 2^(a*d*(1+Nat.log 2 (1+Nat.log 2 (d+4)))) * (n+2)^t) := by
  let B : Orbits.Levels 40 k (frameServices r h) :=
    ⟨levels,A,b,fun d hd w hw hf f hv i s hs => L d hd w hw hf f hv i s hs.1 hs.2⟩
  let X : Algorithm k (registeredStrategy c r h ordinary correct priced) := ⟨large,F,e,S⟩
  have he := levelsProgram_bound c r h ordinary correct priced hk B X
  refine ⟨_,_,_,?_,fun n d G H input hg hh hi => answers_iff.mp (he n d G H input hg hh hi)⟩
  exact Nat.succ_pos _

#print axioms Orbits.restriction
#print axioms Orbits.Meet.build
#print axioms Orbits.assemble
#print axioms GI.levelsProgram_bound
#print axioms GI.main_of_models_and_levels
#print axioms fixed_program

end GI.Verification.FirstLevelsAudit
