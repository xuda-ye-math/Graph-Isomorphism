import Isomorphism.First.Caller.Direct.Enter

/-!
# The joint service after computing labels

A labelled operand consists of the label word followed by the original
factor packet. The sole remaining dialogue is the successful merge on
this particular label action. Its uncompressed output is returned in
the original faithful coordinates.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian

open GI.RAM GI.RAM.First.Sweep GI.Tables

variable {d a : ℕ} {r : Rates} {aut : AutFamily a}

structure Labelled (deg k : ℕ) (r : Rates) (aut : AutFamily a) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (w : Payload) (h : GammaHat d w.baseGroup)
      (hf : w.FaithfulFirst) (f : w.FirstReplies h hf (localRates r a)),
    (∀ q : w.FirstTask h hf (localRates r a), q.val.Good w.p (f q)) →
    ∀ x : Tables.Residual (w.firstBase h hf) (w.firstTable h hf) 10, x.Valid →
      let F := picked r hd (aut d hd) x
      ∀ ha : ¬ IsMulCommutative F.U,
      let D := body r hd (aut d hd) x F ha
      ∀ s, (localPort (deg+13)).prepared d s → s.reg (30+deg) = Orbits.bits w h hf →
        s.reg (42+deg) = (adjustInput x).reverse →
        LocalRun (Resolve.rawPort k w h hf f) code
          (s.set 0 (operand (r := r) (aut := aut) hd w h hf x F ha))
          (s.set 0 (rawAnswer x (D.run f))) (D.requests f)
          (A * (work w h hf f x D)^b)

variable (hd : 5 ≤ d) (w : Payload) (h : GammaHat d w.baseGroup)
    (hf : w.FaithfulFirst) (f : w.FirstReplies h hf (localRates r a))
    (x : Tables.Residual (w.firstBase h hf) (w.firstTable h hf) 10)
    (F : Fixed.First (Fixed.task x).image) (ha : ¬ IsMulCommutative F.U)

theorem setup_le :
    span (w.firstBase h hf) (w.firstTable h hf) + setup r hd (aut d hd) x F ha ≤
      16 * work w h hf f x (body r hd (aut d hd) x F ha) := by
  change 2 + d + (16+(Orbits.bits w h hf).length) + _ + _ ≤ _
  unfold work cost
  erw [body,Query.localCost,Query.localCost]
  omega

end GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian
