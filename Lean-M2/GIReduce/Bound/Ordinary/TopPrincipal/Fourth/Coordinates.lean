import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.Adapter

/-!
# Elementary completion with bounded coordinate cells

All homogeneous leaves are replaced by local coordinate plans.
The original bounds on the new active requests remain unchanged.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Completion.Coordinates

open GI.Bound GI.Tables TopPrincipal

variable {d a b R : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Ordinary.Frame j}
    {c q : Rules} {r : Rates} {u : Monomial} {ord : Simple.ExceptionalOrder.{0} d a}
    (he : F.Exact) (s : Matching.Kit c q r j a b) (e : ℕ) (h : Fits F hd c ord)
    (aut : Simple.ExceptionalAut.{0} d a) (A : Ticket.CoordinatePlans F hd c.index a R u)

def run : Active.Tree F hd q c.index j.Reply :=
  Homogeneous.run he s e h aut (Ticket.coordinateLeaves he s A)

variable (f : Active.Answers F hd q c.index)

theorem correct (hf : ∀ y ∈ (run he s e h aut A).requests f, y.Good (f y)) :
    j.Good ((run he s e h aut A).run f) :=
  Homogeneous.correct he s e h aut _ f (Ticket.coordinate_valid he s A _) hf

theorem product :
    (((run he s e h aut A).requests f).map Active.order).prod ≤ Nat.card F.project.range :=
  Homogeneous.product he s e h aut _ f

theorem count :
    (((run he s e h aut A).requests f).map Active.weight).sum *
        (d+2+Nat.clog 2 (j.single hd).measure)^c.index ≤
      Nat.log 2 (Nat.card F.project.range) :=
  Homogeneous.count he s e h aut _ f

theorem priced :
    (run he s e h aut A).localCost f ≤
      (Refined.work a b e r (principalWork r (Fourth.work r a u))).eval
        (Scales.mk d).F j.measure ∧
    ((run he s e h aut A).requests f).length ≤
      (Refined.visits a r (principalCalls r (Fourth.calls r a))).eval
        (Scales.mk d).P j.measure :=
  Homogeneous.priced he s e h aut _ f (Ticket.coordinate_priced he s A _)

end GI.Faithful.Ordinary.Elementary.Completion.Coordinates
