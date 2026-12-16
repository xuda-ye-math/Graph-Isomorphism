import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import Isomorphism.Frames
import GIMachine.Stacks.Binary

/-!
# The only remaining structural algorithm input

The additional algorithm handles ordinary frames on which all current
exits failed. The bounded vector algorithm is defined inside the strategy.
Unfold the request semantics, the witness and the bit bound independently.
-/

namespace GI.Verification.ResidualFrameAudit

open GI.Faithful GI.Tables

variable (c : Ordinary.Rules) (r : Rates) (k : ℕ) (h : GI.CFSG.Factors)
  (S : ∀ d (hd : 5 ≤ d), Ordinary.Matching.Residual c d hd (h.aut (d := d)).order)
  (cert : ∀ d hd, (S d hd).Correct ∧ (S d hd).Priced)

noncomputable def assembled : Graph.Strategy :=
  frameStrategy c r k h S (fun d hd => (cert d hd).1) (fun d hd => (cert d hd).2)

theorem answer :
    let M := assembled c r k h S cert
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
    (sim : Graph.Simulation ctx (assembled c r k h S cert)) :
    ∃ (program : RAM.Program) (C u v : ℕ), 0 < C ∧
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        ∃ ans, Correct G H ans ∧ RAM.RunsIn program input ((Codec.answer n).put ans)
          (C * 2 ^ (u * d * (1 + Nat.log 2 (1 + Nat.log 2 (d + 4)))) * (n + 2) ^ v) := by
  obtain ⟨program,C,u,v,hC,H⟩ := main_of_models_and_frames c r k h S
    (fun d hd => (cert d hd).1) (fun d hd => (cert d hd).2) controller sim
  exact ⟨program,C,u,v,hC,fun n d G J input hG hJ he =>
    answers_iff.mp (H n d G J input hG hJ he)⟩

#print axioms answer
#print axioms result
#print axioms GI.main_of_models_and_frames
#print axioms GI.payload_of_matchingFrames
#print axioms GI.modelAffine_priced
#print axioms GI.Vector.Affine.principal_priced
#print axioms GI.Vector.Affine.selector_priced
#print axioms GI.Vector.Affine.affine_priced
#print axioms GI.FiniteAlgebra.Nonunit.run
#print axioms GI.RAM.Stacks.FiniteLetters.run
#print axioms GI.RAM.Stacks.Binary.subroutine

end GI.Verification.ResidualFrameAudit
