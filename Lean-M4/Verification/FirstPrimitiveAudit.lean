import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import Isomorphism.First.Caller.Dispatch.Registered

/-!
# Expanded audit of the two remaining block specifications

The first operand is called only after image overflow. Its natural
inputs, exact aligned word and dynamic cap are expanded below.
The second operand is the large candidate source. Both use one
ordered trace per instance and one static RAM syntax.
-/

namespace GI.Verification.FirstPrimitiveAudit

open GI.RAM GI.Graph GI.Graph.FirstPlans GI.Graph.FirstPlans.Frame
open GI.Graph.FirstPlans.Alternative.Candidate
open GI.Graph.FirstPlans.Alternative.Candidate.Source
open GI.Tables

variable (c : Faithful.Ordinary.Rules) (r : Rates) (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d), Faithful.Ordinary.Exact.Registered c d hd
      (h.aut (d := d)).order)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)
    {k : ℕ} (hk : 65 ≤ k)
    (service large : Block) (A b F e : ℕ)

def OverflowRun (k : ℕ) (service : Block) (A b : ℕ) : Prop :=
  ∀ d (hd : 5 ≤ d) (w : Graph.Payload) (hw : GammaHat d w.baseGroup)
    (hf : w.FaithfulFirst) (f : w.FirstReplies hw hf (Fixed.Prefix.finalRates r modelExponent)),
    (∀ q : w.FirstTask hw hf (Fixed.Prefix.finalRates r modelExponent),
      q.val.Good w.p (f q)) →
    ∀ x : Tables.Residual (w.firstBase hw hf) (w.firstTable hw hf) 10,
      Compatible x.source (entries x.c) → SmallCells w.p x.c →
    let t := w.firstTable hw hf
    let R := w.firstBase hw hf
    let D := (Fixed.Prefix.service r hd h.aut).expand R t x
    let packet := (t.packet R).encode
    let raw := (First.Blocks.raw R x.p x.a x.c x.u).encode
    let cap := (Scales.mk d).P^11 * (16+packet.length)^11
    ∀ s, (localPort 52).prepared d s → s.reg 70 = packet → s.reg 0 = raw →
      ∃ j, Block.Eval (Resolve.rawPort k w hw hf f) service s
        (s.set 0 (Orbits.wire w hw hf (D.run f))) j (D.requests f) ∧
        j ≤ A * (packet.length+2+d+D.localCost f+
          ((D.requests f).map (Resolve.volume w hw hf)).sum + raw.length + cap)^b

theorem guards {G : Type} [Group G] {d p : ℕ} {R : Faithful.Numbered d p G}
    {t : Tables.Input G} (x : Tables.Residual R t 10) :
    x.action.Primitive ∧ d < x.degree ∧ x.degree ≤ t.rows ∧
      (Scales.mk d).P^11 * (16+(t.packet R).encode.length)^11 <
        Nat.card x.action.toPerm.range :=
  ⟨x.primitive,x.large,(x.p.count_le _).trans x.rows,x.order⟩

def LargeRun (M : Strategy) (k : ℕ) (large : Block) (F e : ℕ) : Prop :=
  ∀ d (hd : 5 ≤ d) (x : Faithful.Input d) (hs : 1 < x.degree)
      (hp : (Scales.mk d).P < x.degree + 2) (g : Replies M.params x),
    (∀ y : Proposal M.params x, y.val.Good (g y)) →
    let q := (M.services d hd).passes.stage.expand x hs hp
    ∃ j, Eval (channel k x g) large (live x.degree x.payload.encode)
      (live x.degree (x.encodeReply (q.run g))) (q.requests g) j ∧
      j ≤ F * (x.degree + 2 + d + q.localCost g)^e

include hk in
theorem fixed_program (L : OverflowRun r h k service A b)
    (S : LargeRun (registeredStrategy c r h ordinary correct priced) k large F e) :
    ∃ C a t : ℕ, 0 < C ∧
      ∀ n d (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        ∃ ans, Correct G H ans ∧ RunsIn (primitiveProgram k service large) input
          ((Codec.answer n).put ans)
          (C * 2^(a*d*(1+Nat.log 2 (1+Nat.log 2 (d+4)))) * (n+2)^t) := by
  let B : Layers.ResidualBlock 40 k (frameServices r h) :=
    ⟨service,A,b,fun d hd w hw hf f hv x hx s hs =>
      L d hd w hw hf f hv x hx.1 hx.2 s hs.1 hs.2⟩
  let X : Algorithm k (registeredStrategy c r h ordinary correct priced) := ⟨large,F,e,S⟩
  have he := primitiveProgram_bound c r h ordinary correct priced hk B X
  refine ⟨_,_,_,?_,fun n d G H input hg hh hi => answers_iff.mp (he n d G H input hg hh hi)⟩
  exact Nat.succ_pos _

#print axioms guards
#print axioms First.Cap.run
#print axioms First.Scan.routine
#print axioms Layers.Short.build
#print axioms Layers.ListedBlock.build
#print axioms Layers.Long.build
#print axioms Layers.fromResidual
#print axioms Layers.walk_run
#print axioms GI.primitiveCell_code
#print axioms GI.primitiveProgram_bound
#print axioms GI.main_of_models_and_primitive
#print axioms fixed_program

end GI.Verification.FirstPrimitiveAudit
