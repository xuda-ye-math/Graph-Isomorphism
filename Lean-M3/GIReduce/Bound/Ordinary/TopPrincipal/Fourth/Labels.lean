import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.Stabilizer

/-!
# Elementary completion from local stabilizer algorithms

The hypothesis concerns only the stabilizers of coordinate labels
on the actual last frame. No homogeneous transport oracle occurs.
The active requests retain the original product and count bounds.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Completion.Labels

open GI.Bound GI.Tables TopPrincipal

variable {d a b R : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Ordinary.Frame j}
    {c q : Rules} {r : Rates} {u : Monomial} {ord : Simple.ExceptionalOrder.{0} d a}
    (he : F.Exact) (s : Matching.Kit c q r j a b) (e : ℕ) (h : Fits F hd c ord)
    (aut : Simple.ExceptionalAut.{0} d a) (A : Ticket.Stabilizers F hd c.index aut R u)

def run : Active.Tree F hd q c.index j.Reply :=
  Refined.run he s e h aut (Ticket.onChain he s aut (Ticket.fromStabilizers A))

variable (f : Active.Answers F hd q c.index)

theorem correct (hf : ∀ y ∈ (run he s e h aut A).requests f, y.Good (f y)) :
    j.Good ((run he s e h aut A).run f) :=
  Refined.correct he s e h aut _ f
    (Ticket.onChain_correct he s aut (Ticket.fromStabilizers A) f) hf

theorem product :
    (((run he s e h aut A).requests f).map Active.order).prod ≤ Nat.card F.project.range :=
  Refined.product he s e h aut _ f

theorem count :
    (((run he s e h aut A).requests f).map Active.weight).sum *
        (d+2+Nat.clog 2 (j.single hd).measure)^c.index ≤
      Nat.log 2 (Nat.card F.project.range) :=
  Refined.count he s e h aut _ f

def work (a b e : ℕ) (r : Rates) (u : Monomial) :=
  Refined.work a b e r (principalWork r (Fourth.work r a (Fourth.lifted u)))

def visits (a : ℕ) (r : Rates) :=
  Refined.visits a r (principalCalls r (Fourth.calls r a))

theorem priced :
    (run he s e h aut A).localCost f ≤ (work a b e r u).eval (Scales.mk d).F j.measure ∧
    ((run he s e h aut A).requests f).length ≤ (visits a r).eval (Scales.mk d).P j.measure :=
  Refined.priced he s e h aut _ f (Ticket.onChain_priced he s aut (Ticket.fromStabilizers A) f)

end GI.Faithful.Ordinary.Elementary.Completion.Labels
