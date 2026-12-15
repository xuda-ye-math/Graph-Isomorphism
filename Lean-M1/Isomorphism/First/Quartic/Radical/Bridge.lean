import Isomorphism.First.Quartic.Radical.External

/-!
# Transitive block from the labelled machine

The caller uses a fixed amount of register space in addition to the
width required by the evaluator. It passes the original table while
leaving the saved alignment untouched.
-/

namespace GI.Quartic.Table.Transitive

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.Formula GI.RAM.First.Sweep GI.Tables

variable {r : Rates}

def Evaluates (r : Rates) := Active.Run (Call.B (r := r)) Call.paired Call.output Call.log

private theorem cost (p q : ℕ → ℕ) (hp : Poly p) (hq : Poly q) (r : Rates) :
    ∃ A b : ℕ, ∀ N : ℕ, 0 < N →
      1 + p (limit r N) + q (limit r N) ≤ A * N ^ b := by
  obtain ⟨A,b,h⟩ := ((Poly.const 1).add (hp.comp (limit_poly r))).add (hq.comp (limit_poly r))
  refine ⟨A*2^b,b,fun N hn => ?_⟩
  rw [Nat.mul_assoc,← Nat.mul_pow]
  exact (h N).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

set_option maxHeartbeats 550000 in
theorem compiled (h : Evaluates r) :
    ∃ width, ∀ deg k, deg + width ≤ k →
      Nonempty (SingleBlock deg k (Layers.Quartic.headerSpec r)) := by
  obtain ⟨width,h⟩ := h
  refine ⟨18 + width,fun deg k hk => ?_⟩
  obtain ⟨C,q,hq,run⟩ := h (deg + 18) k (by omega)
  obtain ⟨P,p,hp,pre⟩ := First.Quartic.Transitive.prepend_program deg
  obtain ⟨A,b,bound⟩ := cost p q hp hq r
  refine ⟨⟨.seq (.basic P) C,A,b,?_⟩⟩
  intro d hd w hw hf g hg x hx z n τ hb c hn ht hm hc cmd s hs hs' _
  let j : Lower.Case r := ⟨d,hd,w,hw,hf,x,hx,g,hg⟩
  let v : Call r := ⟨j,n,τ,hb,c,hn,ht,hm,hc⟩
  obtain ⟨hN,ho,hi,hx'⟩ := v.controlled
  have first := pre v.original v.input (limit r j.N) ho hi s (fun i h => hs.1 i (.inr h)) hs'
  have last := v.relay (run v (limit r j.N) hN hx' s hs)
  exact (LocalRun.after first last).mono (bound j.N j.nonzero)

end GI.Quartic.Table.Transitive
