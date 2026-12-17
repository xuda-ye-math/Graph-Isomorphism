import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import Isomorphism.First.Alternative.Direct.Registered

/-!
# Independent checks for the observed direct charge and the stack route

State the price from the actual trace, the degree test, and the
remaining large-node condition explicitly. The latter supplies no
recursive execution and no code on a small entry.
-/

namespace GI.Verification.DirectChargeAudit

open GI.RAM GI.Faithful GI.Faithful.Window GI.Graph.FirstPlans

theorem actual {d : ℕ} (x : Faithful.Input d) (b e : ℕ) :
    let q := task x
    let z := Bridge.algorithm.run q
    let answer := restore x z.1
    let paid := z.2 + localWork e x
    q.size ^ 12 ≤ paid ∧ q.setup + z.2 ≤ paid ∧
      x.payload.encode.length + (x.encodeReply answer).length ≤ paid ∧
      q.size^b + (q.setup + z.2)^120 + x.payload.encode.length +
        (x.encodeReply answer).length ≤ paid^(max b 120 + 2) :=
  ⟨Actual.power_le _ _ _, Actual.setup_le _ _ _, Actual.io_le _ _ _ Bridge.correct,
    Actual.combined _ _ _ Bridge.correct b⟩

theorem selection (n d : ℕ) (tail : Bits) {yes no : Program} {s t : State} {m : ℕ}
    (hn : s.reg 0 = Codec.nat.put n ++ tail) (hd : s.reg 26 = Codec.nat.put d)
    (hs : ∀ i, 1 ≤ i → i ≤ 25 → s.reg i = [])
    (exec : RunsTo (if n+2 ≤ 2^(Nat.clog 2 (d+2))^2 then yes else no) s t m) :
    RunsTo (WindowGuard.select yes no) s t (200*(n+2+d)^2 + m) :=
  WindowGuard.select_run n d tail hn hd hs exec

theorem small (M : Graph.Strategy) (e : ℕ) {d : ℕ} (hd : 5 ≤ d) (x : Faithful.Input d)
    (hs : x.degree + 2 ≤ (Scales.mk d).P) :
    let y := (Alternative.drivers M e d hd).solve x
    x.Good y.answer ∧ y.tree.cost ≤ Budget 1
      (max (Faithful.Window.exponent M.params.fallback fullCost e) M.params.price.work.param)
      M.params.b x.degree d ∧
    ∀ k (s : State), s.reg 0 = x.payload.encode →
      (∀ i, (1 ≤ i ∧ i ≤ 25) ∨ 26 + k ≤ i → s.reg i = []) →
      RunsTo (RAM.Window.directProgram k) s (s.set 0 (x.encodeReply y.answer))
        (RAM.Window.directFactor k * y.tree.cost^120) := by
  refine ⟨Alternative.correct M e d hd x, Alternative.cost M e d hd x, ?_⟩
  intro k s hi hready
  have he := Alternative.small M e d hd x (.inr hs)
  dsimp only at he
  have ha := congrArg Prod.fst he
  have hc := congrArg Prod.snd he
  dsimp only at ha hc
  rw [ha, hc]
  exact RAM.Window.direct_run k e x s hi hready

open GI.Graph.FirstPlans.Alternative.Direct

theorem expanded (c : Ordinary.Rules) (r : Tables.Rates) (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Exact.Registered c d hd (h.aut (d := d)).order)
    (correct : ∀ d hd, (ordinary d hd).Correct) (priced : ∀ d hd, (ordinary d hd).Priced)
    {ctx : Graph.Interface} (controller : Graph.Controller ctx) (k : ℕ)
    (caller : Caller ctx (inner k) (frameTables r h))
    (body : RAM.Driver.Code) (A b : ℕ)
    (large : ∀ d (hd : 5 ≤ d) (x : Faithful.Input d),
      1 < x.degree → 2^(Nat.clog 2 (d+2))^2 < x.degree + 2 →
      ∀ f : ∀ y : (layout d).Child x, y.val.Reply,
        (∀ y : (layout d).Child x, y.val.Good (f y)) →
        let q := (registeredDrivers c r h ordinary correct priced d hd).step x
        ∃ n, RAM.Driver.Intervals registers body ((inner k).prepared d) (wire d) x f q
            (.start x.payload.encode) n ∧ n ≤ A * (x.degree + 2 + d + q.localCost f)^b) :
    ∃ (p : Program) (C u v : ℕ), 0 < C ∧
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        ∃ ans, Correct G H ans ∧ RunsIn p input ((Codec.answer n).put ans)
          (C * 2 ^ (u*d*(1 + Nat.log 2 (1 + Nat.log 2 (d+4)))) * (n+2)^v) := by
  obtain ⟨p,C,u,v,hC,hp⟩ := main_of_models_and_largeStack c r h ordinary correct priced
    controller caller ⟨body,A,b,large⟩
  exact ⟨p,C,u,v,hC,fun n d G J input hG hJ he =>
    answers_iff.mp (hp n d G J input hG hJ he)⟩

#print axioms actual
#print axioms selection
#print axioms small
#print axioms Actual.passes_correct
#print axioms Actual.passes_priced
#print axioms Actual.resolve_rejected
#print axioms Alternative.first_cost
#print axioms Alternative.payload
#print axioms Alternative.Direct.intervals
#print axioms Alternative.Direct.linked_price
#print axioms GI.main_of_models_and_largeStack
#print axioms expanded

end GI.Verification.DirectChargeAudit
