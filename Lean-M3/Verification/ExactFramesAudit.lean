import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import Isomorphism.ExactFrames
import GIReduce.Bound.Ordinary.Exact.Preserve

/-!
# Exact-frame audit

Expand the domain of the continuation, its solution requirement,
the three bounds on every reply trace and the final uniform machine
statement. The degree bound is a promise on the input graphs. The
program is chosen before the degree and receives no degree word.
-/

namespace GI.Verification.ExactFramesAudit

open GI.Faithful GI.Tables GI.Bound GI.Faithful.Ordinary

variable (c : Rules) (r : Rates) (k : ℕ) (h : GI.CFSG.Factors)
    (S : ∀ (d : ℕ) (hd : 5 ≤ d) (j : Internal d) (F : Frame j),
      F.top.ker = F.kernel → Matching.Blocked F hd c (h.aut (d := d)).order →
      Query (fun z : F.Request c => z.val.Reply) j.Reply)
    (cert : ∀ (d : ℕ) (hd : 5 ≤ d) (j : Internal d) (F : Frame j)
      (ht : F.top.ker = F.kernel) (hb : Matching.Blocked F hd c (h.aut (d := d)).order)
      (f : ∀ z : F.Request c, z.val.Reply),
      let q := S d hd j F ht hb
      ((∀ z ∈ q.requests f, z.val.Good (f z)) →
        (GeneratorCoset.interpret (q.run f)).solutions = j.left.solutions ∩ j.right.solutions ∧
          ∀ a, q.run f = some a → a.generators.length ≤ j.degree^2) ∧
      q.localCost f ≤ c.prices.work.eval (Scales.mk d).F j.measure ∧
      (q.requests f).length ≤ c.prices.calls.eval (Scales.mk d).P j.measure ∧
      ∀ z ∈ q.requests f, z.val.measure ≤ c.prices.bits.eval (Scales.mk d).P j.measure)

def structural (d : ℕ) (hd : 5 ≤ d) : Exact.Structural c d hd (h.aut (d := d)).order :=
  ⟨S d hd⟩

include cert in
theorem correct (d : ℕ) (hd : 5 ≤ d) : (structural c h S d hd).Correct :=
  fun j F ht hb f => (cert d hd j F ht hb f).1

include cert in
theorem priced (d : ℕ) (hd : 5 ≤ d) : (structural c h S d hd).Priced :=
  fun j F ht hb f => (cert d hd j F ht hb f).2

noncomputable def assembled : Graph.Strategy :=
  exactFrameStrategy c r k h (structural c h S) (correct c h S cert) (priced c h S cert)

theorem payload :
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
  rw [he,Graph.Payload.answer,Graph.Payload.acting,Subgroup.mem_inf,Graph.mem_point_string]
  rfl

theorem expanded {ctx : Graph.Interface} (controller : Graph.Controller ctx)
    (sim : Graph.Simulation ctx (assembled c r k h S cert)) :
    ∃ (program : RAM.Program) (C u v : ℕ), 0 < C ∧
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        ∃ ans, Correct G H ans ∧ RAM.RunsIn program input ((Codec.answer n).put ans)
          (C * 2 ^ (u * d * (1 + Nat.log 2 (1 + Nat.log 2 (d + 4)))) * (n + 2) ^ v) := by
  obtain ⟨program,C,u,v,hC,H⟩ := main_of_models_and_exactFrames c r k h (structural c h S)
    (correct c h S cert) (priced c h S cert) controller sim
  exact ⟨program,C,u,v,hC,fun n d G J input hG hJ he =>
    answers_iff.mp (H n d G J input hG hJ he)⟩

#print axioms GI.Faithful.Ordinary.whole_exact
#print axioms GI.Faithful.Ordinary.cut_exact
#print axioms GI.Faithful.Ordinary.Frame.Exact.upper
#print axioms GI.Faithful.Ordinary.Frame.Exact.paired
#print axioms GI.Faithful.Ordinary.Exact.Structural.lower_correct
#print axioms GI.Faithful.Ordinary.Exact.Structural.lower_priced
#print axioms GI.main_of_models_and_exactFrames
#print axioms payload
#print axioms expanded

end GI.Verification.ExactFramesAudit
