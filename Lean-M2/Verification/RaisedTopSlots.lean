import GITheory.FPT.Classification
import GITheory.FPT.Local
import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.TopService.Slots

/-!
# Audit of the remaining geometric input

The intermediate obligation is expanded to the inequalities for
the actual terminal child. The required conclusion checks the raw
affine transporter and both root costs for every answer function.
-/

namespace GI.Verify.RaisedTopSlots

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Raised GI.Faithful.Ordinary.Elementary
open GI.Faithful.Ordinary.Elementary.Completion GI.Vector.Affine.Frame.Coordinate
open GI.Faithful.Inflated GI.Simple GI.Height
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k a l : ℕ} {m v : Monomial} {hd : 5 ≤ d} (t : Plan)
    (main : GI.CFSG.Factors) (T : Tables.Reduction t.rates d)
    (hT : T.Correct) (hp : T.Priced) (ord : ExceptionalOrder.{0} d t.a)
    (est : OuterBudget.EstimatesAt GI.CFSG.Scale.floor) (aff : AffineSolver d k) (ha : aff.Priced t.b)
    (aut : ExceptionalAut.{0} d a) (aux : SpanService) (b : ℕ)

include main T hT hp ord est aff ha aux in
theorem installed
    (M : ∀ {j u : Internal d} (R : Frame j) (F : Frame u),
      R.Exact → F.Exact → R.Raised F (copySize.substitute t.domain) t.depth →
      ∀ (x : Call F hd k) (y : Ticket.Top x) (hn : 0 < y.frame.dimension),
      let C := Ticket.lastChain aut (d+2) x y hn
      let cap := TopPrincipal.Projected.cap u v a l
      cap < C.last.child.Scalars.index →
      (cap < C.packed.packet.cover.index ∨ 8*l*d < C.packed.packet.cover.count) →
      (d+2)^l < C.last.child.dimension →
      Model C.packed (m.eval (Scales.mk d).F u.measure)) :
    let plan := TopService.reserve t a (Ticket.longPrice a l m v b)
    ∃ S : plan.Services hd k, ∀ {j u : Internal d} (R : Frame j) (F : Frame u)
      (hr : R.Exact) (he : F.Exact) (h : R.Raised F (copySize.substitute t.domain) t.depth)
      (x : Call F hd k) (y : Ticket.Top x) (f : R.ShortAnswers plan.rules),
      let z := (S.top R F hr he h).run x y
      z.localCost f ≤ plan.other.prices.work.eval (Scales.mk d).F j.measure ∧
      (z.requests f).length ≤ plan.other.prices.calls.eval (Scales.mk d).P j.measure ∧
      ((∀ w ∈ z.requests f, w.val.Good (f w)) →
        (GeneratorCoset.interpret (z.run f)).solutions =
          {g | x.request.task.leaf.job.f (y.lift g) = x.request.task.leaf.job.target} ∧
        ∀ w, z.run f = some w → w.generators.length ≤ F.degree * F.degree) := by
  let S := TopService.installSlots (hd := hd) (l := l) (m := m) (v := v)
    t main T hT hp ord est aff ha aut aux b (by
      intro j u R F hr he h x y hn hlong
      refine M R F hr he h x y hn hlong.image ?_ hlong.dimension
      by_contra! hbad
      exact hlong.packet hbad)
  refine ⟨S, ?_⟩
  intro j u R F hr he h x y f
  let A := S.top R F hr he h
  refine ⟨(A.priced x y f).1, (A.priced x y f).2, ?_⟩
  intro hf
  have hv := A.valid x y f hf
  refine ⟨hv.1, ?_⟩
  simpa only [Nat.card_fin] using hv.2

#print axioms TopService.reserve_sized
#print axioms TopService.reserve_retained
#print axioms TopService.reserve_engine
#print axioms TopService.installPlans
#print axioms TopService.installShort
#print axioms TopService.installSlots
#print axioms installed

end GI.Verify.RaisedTopSlots
