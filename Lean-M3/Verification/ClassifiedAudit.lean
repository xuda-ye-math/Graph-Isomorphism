import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import Isomorphism.Classified

/-!
# Checking the reduced end-to-end implication

The first test uses the classification in named models. The controller
uses only the alternatives for simple factors. Each of the four procedures has separate
correctness and price hypotheses. The controller and its simulation
operate with the same concrete strategy on every input.
-/

namespace GI.Verification.ClassifiedAudit

open GI.Tables GI.Faithful

theorem bridge (h : GI.CFSG) (T : Type) [Group T]
    [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] :
    Simple.NaturalAlternating T ∨ Simple.ClassicalFamily T ∨ Simple.BoundedRoot.{0,0} T GI.CFSG.rootExponent :=
  h.sizeCase T

theorem barrier {d k : ℕ} {J : TopBase d} (w : Layer.Barrier J k) (h : w.NoPrime) :
    ¬ PrimeSeries J.cover.denote ⊤ :=
  fun e => w.not_supersolvable h (PrimeSeries.iff.mp e)

variable (p : Parameters) (r : Rates) (k : ℕ) (h : GI.CFSG.Factors)
  (S : ∀ d, 5 ≤ d → PrimeServices p d)
  (cut : ∀ d hd, (S d hd).cut.Correct ∧ (S d hd).cut.Priced)
  (ordinary : ∀ d hd, (S d hd).ordinary.Correct ∧ (S d hd).ordinary.Priced)
  (projection : ∀ d hd, (S d hd).projection.Correct ∧ (S d hd).projection.Priced p.layers)
  (direct : ∀ d hd, (S d hd).direct.Correct ∧ (S d hd).direct.Priced p.direct)

noncomputable def linked : Graph.Strategy :=
  classifiedStrategy p r k S
    (fun d hd => ⟨(cut d hd).1,(ordinary d hd).1,(projection d hd).1,(direct d hd).1⟩)
    (fun d hd => ⟨(cut d hd).2,(ordinary d hd).2,(projection d hd).2,(direct d hd).2⟩) h

theorem answer :
    let M := linked p r k h S cut ordinary projection direct
    ∀ (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
      (hw : GammaHat d (Subgroup.closure {g | g ∈ w.body.1})) (_ : w.FaithfulFirst),
      let l := M.reply w hd hw
      (∀ g, g ∈ Subgroup.closure {z | z ∈ l} ↔
        g ∈ Subgroup.closure {z | z ∈ w.body.1} ∧ ∀ i, w.body.2 (g.2 i) = w.body.2 i) ∧
      l.length ≤ w.p ^ 2 ∧
      (M.raw w hd hw).2 ≤ 1 * 2 ^ (M.work.param * d * (1 + Nat.log 2 (1 + Nat.log 2 (d + 4)))) *
        (w.encode.length + 2) ^ (4 * M.work.size) := by
  intro M d hd w hw hf l
  obtain ⟨he,hl⟩ := M.correct hd w hw hf
  refine ⟨?_,pow_two w.p ▸ hl,M.price hd w hw⟩
  intro g
  change g ∈ listGroup (M.reply w hd hw) ↔ _
  rw [he, Graph.Payload.answer,Graph.Payload.acting,Subgroup.mem_inf,Graph.mem_point_string]
  rfl

theorem result {ctx : Graph.Interface} (controller : Graph.Controller ctx)
    (sim : Graph.Simulation ctx (linked p r k h S cut ordinary projection direct)) :
    ∃ (program : RAM.Program) (C u v : ℕ), 0 < C ∧
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        ∃ ans, Correct G H ans ∧ RAM.RunsIn program input ((Codec.answer n).put ans)
          (C * 2 ^ (u * d * (1 + Nat.log 2 (1 + Nat.log 2 (d + 4)))) * (n + 2) ^ v) := by
  obtain ⟨program,C,u,v,hC,H⟩ := main_of_classification p r k S
    (fun d hd => ⟨(cut d hd).1,(ordinary d hd).1,(projection d hd).1,(direct d hd).1⟩)
    (fun d hd => ⟨(cut d hd).2,(ordinary d hd).2,(projection d hd).2,(direct d hd).2⟩) h
    controller sim
  exact ⟨program,C,u,v,hC,fun n d G J input hG hJ he =>
    answers_iff.mp (H n d G J input hG hJ he)⟩

#print axioms bridge
#print axioms barrier
#print axioms answer
#print axioms result
#print axioms GI.main_of_classification

end GI.Verification.ClassifiedAudit
