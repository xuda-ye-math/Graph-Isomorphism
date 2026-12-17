import Isomorphism.First.Caller.Direct.Cost

/-!
# Direct merge at the local question scale

This proof starts with the ordered first generators, feeds both lifted
factor lists to the joint service and recompresses its output. Every
question of the local dialogue is preserved in order.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian

open GI.RAM GI.RAM.First.Sweep GI.Tables

variable {deg k d a : ℕ} {r : Rates} {aut : AutFamily a}
    (J : FactorRoutine) (B : JointBlock deg k r aut)
    (hd : 5 ≤ d) (w : Payload) (h : GammaHat d w.baseGroup)
    (hf : w.FaithfulFirst) (f : w.FirstReplies h hf (localRates r a))
    (hv : ∀ q : w.FirstTask h hf (localRates r a), q.val.Good w.p (f q))
    (x : Tables.Residual (w.firstBase h hf) (w.firstTable h hf) 10)
    (hx : x.Valid) (ha : ¬ IsMulCommutative (picked r hd (aut d hd) x).U)

include hv hx in
theorem local_run (s : State) (hs : (localPort (deg+13)).prepared d s)
    (ht : s.reg (30+deg) = Orbits.bits w h hf) (hr : s.reg (42+deg) = (adjustInput x).reverse) :
    let F := picked r hd (aut d hd) x
    let D := compacted r hd (aut d hd) x F ha
    LocalRun (Resolve.rawPort k w h hf f) (program deg J B.code)
      (s.set 0 (factorInput (Fixed.task x) F x.restricted))
      (s.set 0 (AdjustedBlock.answer x (D.run f))) (D.requests f)
      (bill J B (work w h hf f x D)) := by
  intro F
  dsimp only
  rw [compacted,Query.run_bind,Query.run,Query.requests_bind,Query.requests,List.append_nil]
  let D := body r hd (aut d hd) x F ha
  let N := work w h hf f x D
  have he : work w h hf f x (D.bind fun z => .done (shrink x.scope.base z)) = N := by
    simp only [N,work,cost,Query.requests_bind,Query.requests,List.append_nil,Query.localCost_bind,
      Query.localCost,Nat.add_zero]
  rw [he]
  have hn : span (w.firstBase h hf) (w.firstTable h hf) ≤ 16*N := by
    change 2+d+(16+(Orbits.bits w h hf).length)+_ ≤ _
    unfold N work cost
    omega
  have hin := input_length x F hx hn
  have hp := (J.run (deg+13) (Fixed.task x) F x.restricted s (fun i hi => hs.1 i (.inr hi))).mono
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hin J.b))
  have hi := Driver.register_length hp 0
  rw [State.set_here,State.set_here] at hi
  have hm := B.run d hd w h hf f hv x hx ha s hs ht hr
  have hg := growth hv hm
  rw [State.set_here,State.set_here] at hg
  have hv' : ((D.requests f).map (Resolve.volume w h hf)).sum ≤ N := by
    unfold N work cost
    omega
  have hu : (rawAnswer x (D.run f)).length ≤ rawBound J B N := by
    apply hg.trans
    apply Nat.add_le_add _ (Nat.pow_le_pow_left hv' _)
    exact Nat.add_le_add_right (hi.trans (Nat.add_le_add_right
      ((Nat.le_add_right _ 2).trans hin) _)) _
  exact (LocalRun.after hp hm).before (tail_run x _ hu s hs)

end GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian
