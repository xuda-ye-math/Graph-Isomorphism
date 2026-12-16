import GIReduce.Bound.Ordinary.Enlarge.QuarticTop.Interface
import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.TopService.Promote
import GIReduce.Bound.Quartic.Driver.Accounting
import GIReduce.Bound.Quartic.Driver.Prices

/-!
# Actual requests and composable prices of a top equation

The index estimate is checked along every continuation, including
continuations after invalid answers. Charging an external service by
the input size of each request includes repeated occurrences.
-/

namespace GI.Faithful.Ordinary.Frame.Quartic.EquationTop

open GI.Bound GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.Completion
open GI.Faithful.Ordinary.Frame.Raised.TopService (Confined)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {F : Frame j} {hd : 5 ≤ d} {q : Rules}

theorem index_bound {α : Type} (p : F.ShortProgram q α) (h : Confined p)
    (f : F.ShortAnswers q) : ∀ z ∈ p.requests f, z.val.J.logIndex ≤ F.topLog := by
  induction p with
  | done => simp [Query.requests]
  | charge _ _ ih => exact ih h
  | ask z _ ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact h.1
    exact ih (f z) (h.2 (f z)) w hw

variable (D : EquationTop F hd k q q.prices.work q.prices.calls)
    (x : Call F hd k) (t : Ticket.Top x) (f : F.ShortAnswers q)

theorem within :
    Query.Within (fun y => y.val.measure) f (D.run x t)
      (GI.Quartic.limits q.prices d j.measure) := by
  have hs := GI.Quartic.original_threshold hd
  obtain ⟨hw, hc⟩ := D.priced x t f
  exact ⟨hw, hc.trans (q.prices.calls.monotone hs le_rfl),
    fun z _ => z.property.bits.trans (q.prices.bits.monotone hs le_rfl)⟩

theorem total (cost : F.Request q → ℕ) (unit : Monomial)
    (bound : ∀ y : F.Request q, cost y ≤ unit.eval (GI.Quartic.workScale d) y.val.measure) :
    (D.run x t).totalCost f cost ≤
      (q.prices.work.plus (q.prices.calls.asWork.product
        (unit.substitute q.prices.bits.asWork))).eval (GI.Quartic.workScale d) j.measure :=
  GI.Quartic.total_work ((by decide : 2 ≤ 16).trans j.min_measure) (D.within x t f)
    cost unit (fun y _ => bound y)

end GI.Faithful.Ordinary.Frame.Quartic.EquationTop
