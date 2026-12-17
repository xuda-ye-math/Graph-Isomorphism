import Isomorphism.Residual

/-!
# Audit of the residual strategy

A table algorithm is obtained from the automorphism inequality alone.
In particular the four intersection services, the graph controller and
the RAM simulation are absent from the first proof. The second proof
uses the strategy on concrete payloads. The final check expands the RAM
conclusion with the same program and cost constants for every degree.
-/

namespace GI.Verification.ResidualStrategyAudit

open GI.Tables GI.Faithful

def Bound (d b a : ℕ) : Prop :=
  ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T],
    EmbedsSym d T → d ^ (max 128 b) < Nat.card T → ¬ Simple.NaturalAlternating T →
    ¬ Simple.ProjectiveLinear.{0,0} T → ¬ Simple.ProjectiveSymplectic.{0,0} T →
    ¬ Simple.PairedLinear.{0,0} T 4 →
      Nat.card (MulAut T) ≤ (2 ^ (Nat.clog 2 (d+2) ^ 2)) ^ a

theorem tables (r : Rates) (d b a : ℕ) (hd : 5 ≤ d) (h : Bound d b a) :
    ∃ T : Reduction (Tables.Residual.rates r b a) d, T.Correct ∧ T.Priced :=
  ⟨_,Tables.Residual.verified r hd h⟩

variable (p : Parameters) (r : Rates) (k b a : ℕ) (h : ∀ d, 5 ≤ d → Bound d b a)
  (S : ∀ d, 5 ≤ d → OrdinaryServices p d)
  (cut : ∀ d hd, (S d hd).cut.Correct ∧ (S d hd).cut.Priced)
  (ordinary : ∀ d hd, (S d hd).ordinary.Correct ∧ (S d hd).ordinary.Priced)
  (projection : ∀ d hd, (S d hd).projection.Correct ∧ (S d hd).projection.Priced p.layers)
  (direct : ∀ d hd, (S d hd).direct.Correct ∧ (S d hd).direct.Priced p.direct)

def linked : Graph.Strategy :=
  strategyOfResidual p r k b a h S
    (fun d hd => ⟨(cut d hd).1,(ordinary d hd).1,(projection d hd).1,(direct d hd).1⟩)
    (fun d hd => ⟨(cut d hd).2,(ordinary d hd).2,(projection d hd).2,(direct d hd).2⟩)

theorem answer :
    let M := linked p r k b a h S cut ordinary projection direct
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
    (sim : Graph.Simulation ctx (linked p r k b a h S cut ordinary projection direct)) :
    ∃ (program : RAM.Program) (C u v : ℕ), 0 < C ∧
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        ∃ ans, Correct G H ans ∧ RAM.RunsIn program input ((Codec.answer n).put ans)
          (C * 2 ^ (u * d * (1 + Nat.log 2 (1 + Nat.log 2 (d + 4)))) * (n + 2) ^ v) := by
  obtain ⟨program,C,u,v,hC,H⟩ := main_of_residual p r k b a h S
    (fun d hd => ⟨(cut d hd).1,(ordinary d hd).1,(projection d hd).1,(direct d hd).1⟩)
    (fun d hd => ⟨(cut d hd).2,(ordinary d hd).2,(projection d hd).2,(direct d hd).2⟩)
    controller sim
  exact ⟨program,C,u,v,hC,fun n d G J input hG hJ he =>
    answers_iff.mp (H n d G J input hG hJ he)⟩

#print axioms tables
#print axioms answer
#print axioms result

end GI.Verification.ResidualStrategyAudit
