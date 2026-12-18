import GITheory.FPT.Classification
import GIReduce.Bound.Ordinary.TopPrincipal.Orbit.Fallback

/-!
# Homogeneous engines needing geometry only on long packets

The first construction discharges every short frame with no
auxiliary span or classification input beyond the decomposition
hypothesis. The second passes the remaining long frames to the
geometric construction and the mixed solver.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Completion.Ticket

open GI.Bound GI.Simple GI.Vector.Affine.Frame.Coordinate TopPrincipal
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k a l : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Frame j}
    {aut : ExceptionalAut.{0} d a} {u v : Monomial}

abbrev ShortFrames (F : Frame j) (hd : 5 ≤ d) (k : ℕ)
    (aut : ExceptionalAut.{0} d a) (l : ℕ) (v : Monomial) :=
  ∀ (x : Call F hd k) (t : Top x) (hn : 0 < t.frame.dimension),
    ¬ Projected.Long j v l (lastChain aut (d+2) x t hn)

def shortPlans (H : ShortFrames F hd k aut l v) :
    ReachedPlans F hd k aut (d+2) (Projected.priceBoth a l ⟨0,0⟩ v) := by
  intro x t hn
  let C := lastChain aut (d+2) x t hn
  have hz := C.last.bounds (x.request.task.top_input F t x.request.large).1
  exact Projected.both C v l hd hz (child_dimension x t C.last) ⟨0,0⟩
    fun h => (H x t hn h).elim

abbrev SlotModels (F : Frame j) (hd : 5 ≤ d) (k : ℕ)
    (aut : ExceptionalAut.{0} d a) (l : ℕ) (u v : Monomial) :=
  ∀ (x : Call F hd k) (t : Top x) (hn : 0 < t.frame.dimension),
    Projected.Long j v l (lastChain aut (d+2) x t hn) →
    Model (lastChain aut (d+2) x t hn).packed (u.eval (Scales.mk d).F j.measure)

def longPrice (a l : ℕ) (u v : Monomial) (b : ℕ) :=
  Projected.priceBoth a l (Fourth.lifted (planPrice u b)) v

def useSlotModels (main : GI.CFSG.Factors) (aux : SpanService) (b : ℕ)
    (M : SlotModels F hd k aut l u v) :
    ReachedPlans F hd k aut (d+2) (longPrice a l u v b) := by
  intro x t hn
  let C := lastChain aut (d+2) x t hn
  have hz := C.last.bounds (x.request.task.top_input F t x.request.large).1
  have hm := child_dimension x t C.last
  refine Projected.both C v l hd hz hm (Fourth.lifted (planPrice u b)) fun h => ?_
  let L := modelPlan main aux b x t C.last (M x t hn h)
  exact L.engine (Fourth.lifted_le hz hm L.chart (planPrice u b))

end GI.Faithful.Ordinary.Elementary.Completion.Ticket
