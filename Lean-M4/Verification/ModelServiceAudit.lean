import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import Isomorphism.Models

/-!
# Conditions of the reduced strategy and uniform bit bound

Expand every service contract separately. The proof below builds the
two service certificates, checks the complete generated subgroup, and
keeps the two program assumptions tied to the same strategy.
-/

namespace GI.Verification.ModelServiceAudit

open GI.Faithful GI.Tables

variable (p : Parameters) (r : Rates) (k b : ℕ) (h : GI.CFSG.Factors)
  (S : ∀ d, 5 ≤ d → Inflated.Services p d (max 17408 ((2 * GI.CFSG.rootExponent)^2)) b)
  (cut : ∀ d hd, (S d hd).cut.Correct ∧ (S d hd).cut.Priced)
  (ordinary : ∀ d hd, (S d hd).ordinary.Correct ∧ (S d hd).ordinary.Priced)
  (affine : ∀ d hd, (S d hd).affine.Priced b)
  (direct : ∀ d hd, (S d hd).direct.Correct ∧ (S d hd).direct.Priced p.direct)

noncomputable def assembled : Graph.Strategy :=
  modelStrategy p r k b h S
    (fun d hd => ⟨(cut d hd).1,(ordinary d hd).1,(direct d hd).1⟩)
    (fun d hd => ⟨(cut d hd).2,(ordinary d hd).2,affine d hd,(direct d hd).2⟩)

theorem answer :
    let M := assembled p r k b h S cut ordinary affine direct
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
    (sim : Graph.Simulation ctx (assembled p r k b h S cut ordinary affine direct)) :
    ∃ (program : RAM.Program) (C u v : ℕ), 0 < C ∧
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        ∃ ans, Correct G H ans ∧ RAM.RunsIn program input ((Codec.answer n).put ans)
          (C * 2 ^ (u * d * (1 + Nat.log 2 (1 + Nat.log 2 (d + 4)))) * (n + 2) ^ v) := by
  obtain ⟨program,C,u,v,hC,H⟩ := main_of_models_and_services p r k b h S
    (fun d hd => ⟨(cut d hd).1,(ordinary d hd).1,(direct d hd).1⟩)
    (fun d hd => ⟨(cut d hd).2,(ordinary d hd).2,affine d hd,(direct d hd).2⟩)
    controller sim
  exact ⟨program,C,u,v,hC,fun n d G J input hG hJ he =>
    answers_iff.mp (H n d G J input hG hJ he)⟩

#print axioms answer
#print axioms result
#print axioms GI.main_of_models_and_services

end GI.Verification.ModelServiceAudit
