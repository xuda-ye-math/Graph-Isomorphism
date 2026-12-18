import Isomorphism.Controller.Services
import Isomorphism.Rooted.Bounds.Entry

/-!
# Checks for the end-to-end graph caller

The hypothesis below is exactly the local rooted-pair problem. The
audit conclusion starts at the original input bits and gives the
actual number and bit lengths of calls, including the edgeless case.
-/

namespace GI.Verification.RootedControllerAudit

open Graph Graph.Search RAM

variable {ctx : Interface} {body : Block} {A k : ℕ}

theorem caller (hd : 31 ≤ ctx.degree)
    (rooted : ∀ {n : ℕ} (G H : SimpleGraph (Fin n)) (r t : Rows n),
      Presents r G → Presents t H → 0 < actualDegree r t →
      ∀ (a b : Fin n), leader r a = true →
        componentSize r a = componentSize t b → score r a = score t b →
      ∀ (saved : Bits) (f : StringSolver (internalDegree r t)), Compressed f →
        ∃ result : Option (Graph.Rooted.Map G H a b), ∃ work qs,
          Block.Eval (ctx.port f) body (Graph.Rooted.entry ctx.degree r t saved a b)
            ((Graph.Rooted.entry ctx.degree r t saved a b).set 0 (Graph.Rooted.wire result))
            work qs ∧
          (result = none ↔ ¬ Nonempty (Graph.Rooted.Map G H a b)) ∧
          qs.length ≤ 3 * componentSize r a ∧
          (∀ q ∈ qs, Fits (score r a + score r a) q) ∧ work ≤ A*(n+2)^k) :
    ∃ p : Controller ctx, p.A = 4865+A ∧ p.k = max 8 (k+2) ∧
      ∀ {n : ℕ} (G H : SimpleGraph (Fin n)) (r t : Rows n), Presents r G → Presents t H →
      ∀ f : StringSolver (internalDegree r t), Compressed f →
        ∃ final work qs answer,
          Block.Eval (ctx.port f) p.code (State.initial (encodeInput r t)) final work qs ∧
          Correct G H answer ∧ final.reg 1 = (Codec.answer n).put answer ∧
          qs.length ≤ 3*n^2 ∧
          (∀ q ∈ qs, q.payload.encode.length ≤ 409600*(n+2)^12 ∧
            (replyBits q (f q)).length ≤ 409600*(n+2)^12) ∧
          (encodeInput r t).length + work + (final.reg 1).length ≤ (4865+A)*(n+2)^max 8 (k+2) := by
  have spec : Graph.Rooted.Solves ctx body A k := rooted
  obtain ⟨cost,degree⟩ := Controller.ofRooted_prices hd spec
  exact ⟨Controller.ofRooted hd spec,cost,degree,
    fun _ _ _ _ hr ht _ hf => Controller.ofRooted_trace hd spec hr ht hf⟩

theorem linked (hd : 31 ≤ ctx.degree) (h : Graph.Rooted.Solves ctx body A k)
    (kernel : StringImplementation ctx) :
    ∃ p : Program, ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      Answers p G H input
        (Budget (((4865+A) + 3*kernel.C*409602^kernel.b) * 2^(kernel.a*5*loglogUp 5))
          kernel.a (max (max 8 (k+2)) (2+12*kernel.b)) n d) :=
  ⟨_,fun _ _ _ _ _ => Controller.ofRooted_link hd h kernel⟩

#print axioms caller
#print axioms linked
#print axioms Graph.Controller.uniform_of_rooted
#print axioms Graph.Greedy.Matching.insert_viable
#print axioms Graph.Greedy.budget_reference
#print axioms Graph.Greedy.budget_quadratic
#print axioms Graph.Rooted.Pair.trial
#print axioms Graph.Rooted.Pair.input_ready

end GI.Verification.RootedControllerAudit
