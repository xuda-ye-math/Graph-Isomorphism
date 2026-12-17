import GITheory.FPT.Classification
import GIReduce.Bound.Ordinary.TopPrincipal.Orbit.Price
import GIReduce.Bound.Ordinary.TopPrincipal.Orbit.Select
import GIReduce.Bound.Ordinary.TopPrincipal.Stabilize.Plan

/-!
# Reached plans requiring models only for large projective images

The lower bound is certified by a bounded search on the final
restricted group. It is independent of the requested pair of vectors.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Completion.Ticket

open GI.Bound GI.Simple GI.Vector.Affine.Frame.Coordinate TopPrincipal
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k a R : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Frame j}
    {aut : ExceptionalAut.{0} d a} {u v : Monomial}

abbrev LargeModels (F : Frame j) (hd : 5 ≤ d) (k : ℕ)
    (aut : ExceptionalAut.{0} d a) (R : ℕ) (u v : Monomial) :=
  ∀ (x : Call F hd k) (t : Top x) (hn : 0 < t.frame.dimension),
    v.eval (Scales.mk d).F j.measure < (lastChain aut R x t hn).last.child.Scalars.index →
    Model (lastChain aut R x t hn).packed (u.eval (Scales.mk d).F j.measure)

def largePrice (u v : Monomial) (b : ℕ) :=
  (Projected.price v).plus (Fourth.lifted (planPrice u b))

def useLargeModels (main : GI.CFSG.Factors) (aux : SpanService) (b : ℕ)
    (M : LargeModels F hd k aut R u v) :
    ReachedPlans F hd k aut R (largePrice u v b) := by
  intro x t hn
  let C := (lastChain aut R x t hn).last
  have hz := C.bounds (x.request.task.top_input F t x.request.large).1
  have hm := child_dimension x t C
  let E := GI.Vector.Affine.Frame.Projected.select C.simple C.positive
    (v.eval (Scales.mk d).F j.measure) fun he =>
      let L := modelPlan main aux b x t C (M x t hn he)
      L.engine (Fourth.lifted_le hz hm L.chart (planPrice u b))
  refine GI.Vector.Affine.Frame.Projected.extend E 0 ?_
  rw [zero_add]
  exact (Nat.add_le_add_right (Projected.price_le hz hm v) _).trans
    (Monomial.plus_eval _ _ (Scales.mk d).F_pos ((by decide : 2 ≤ 16).trans j.min_measure))

end GI.Faithful.Ordinary.Elementary.Completion.Ticket
