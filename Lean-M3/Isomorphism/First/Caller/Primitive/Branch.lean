import Isomorphism.First.Caller.Primitive.Price
import Isomorphism.First.Caller.Dispatch.Test

/-!
# Exact branching on the commutativity bit

Only the selected block is executed. Its cost is dominated by one
polynomial in the cost of the full service on this input.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Primitive

open GI.RAM GI.RAM.First.Sweep GI.Tables

variable {deg d k a : ℕ} {r : Rates} {aut : AutFamily a}
    (Y : AffineBlock deg k r aut) (Z : DirectBlock deg k r aut)

def branchRate := Y.A + Z.A

def branchPower := max Y.b Z.b

theorem branch_run (hd : 5 ≤ d) (w : Payload) (h : GammaHat d w.baseGroup)
    (hf : w.FaithfulFirst) (f : w.FirstReplies h hf (Fixed.Prefix.finalRates r a))
    (hv : ∀ q : w.FirstTask h hf (Fixed.Prefix.finalRates r a), q.val.Good w.p (f q))
    (x : Tables.Residual (w.firstBase h hf) (w.firstTable h hf) 10)
    (hx : x.Valid) (s : State) (hs : (localPort (deg+13)).prepared d s)
    (ht : s.reg (30+deg) = Orbits.bits w h hf) (ha : s.reg (42+deg) = (adjustInput x).reverse) :
    let D := core r aut hd w h hf x
    let N := budget r aut hd w h hf f x
    LocalRun (Resolve.rawPort k w h hf f) (select Y.code Z.code)
      (s.set 0 (output r hd (aut d hd) x))
      (s.set 0 (AdjustedBlock.answer x (D.run f))) (D.requests f)
      (3 + branchRate Y Z * N^branchPower Y Z) := by
  dsimp only
  have hw := (specification r aut hd w h hf f x).2.2.2
  have hn := positive r aut hd w h hf f x
  let F := picked r hd (aut d hd) x
  let _ := F.decideAbelian
  by_cases hb : IsMulCommutative F.U
  · have hb' : abelianBit F = true := decide_eq_true hb
    rw [core,choose,dite_eq_left hb] at hw ⊢
    rw [output,hb']
    apply select_yes
    exact (Y.run d hd w h hf f hv x hx hb s hs ht ha).mono
      ((Orbits.scale hw hn (show Y.b ≤ branchPower Y Z from le_max_left _ _)).trans
        (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
  · have hb' : abelianBit F = false := decide_eq_false hb
    rw [core,choose,dite_eq_right hb] at hw ⊢
    rw [output,hb']
    apply select_no
    exact (Z.run d hd w h hf f hv x hx hb s hs ht ha).mono
      ((Orbits.scale hw hn (show Z.b ≤ branchPower Y Z from le_max_right _ _)).trans
        (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))

end GI.Graph.FirstPlans.Frame.Layers.Primitive
