import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import GIReduce.Bound.Ordinary.Enlarge.QuarticTop.Service
import GIReduce.Bound.Ordinary.Enlarge.QuarticTop.Trace
import GIReduce.Table.Fixed.Prefix.Matching
import GIReduce.Bound.Height.Second.Copy

/-!
# Checks for the quartic top equation service

The first test instantiates the compatible table algorithm. The remaining
tests check doubled frames, every possible transcript and the cost of
charging a solver on each occurrence of an external request.
-/

namespace GI.Verification.QuarticTopAudit

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Elementary
open GI.Faithful.Ordinary.Elementary.Completion
open GI.Faithful.Ordinary.Frame.Quartic (EquationTop)
open GI.Faithful.Ordinary.Frame.Quartic.Top (rules equations confined)
open GI.Faithful.Ordinary.Frame.Raised.TopService (Confined)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

theorem uniform (main : GI.CFSG.Factors) :
    ∃ q : Rules, ∀ (d k : ℕ) (hd : 5 ≤ d) {j : Internal d} (F : Frame j), F.Exact →
      Nonempty {D : EquationTop F hd k q q.prices.work q.prices.calls //
        ∀ x t, Confined (D.run x t)} := by
  let r : Tables.Rates := ⟨⟨⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩⟩, ⟨0,0⟩, 0⟩
  refine ⟨rules (Matching.rates r (max 17408 ((2 * GI.CFSG.rootExponent)^2))), ?_⟩
  intro d k hd j F he
  let T := Matching.tables r hd main.aut
  have hT : T.Correct := Matching.tables_correct r hd main.aut
  have hp : T.Priced := Matching.tables_priced r hd main.aut
  exact ⟨⟨equations he T hT hp main, confined he T hT hp main⟩⟩

variable {d k : ℕ} {j : Internal d} {F : Frame j} {hd : 5 ≤ d} {r : Tables.Rates}
    (he : F.Exact) (T : Tables.Reduction r d) (hT : T.Correct) (hp : T.Priced)
    (main : GI.CFSG.Factors)

include he T hT hp main in
theorem doubled (hd : 5 ≤ d) (k : ℕ) (z : GeneratorCoset F.Fiber) :
    let q := rules r
    Nonempty {D : EquationTop (F.originalFrame z) hd k q q.prices.work q.prices.calls //
      ∀ x t, Confined (D.run x t)} :=
  ⟨⟨equations (F.original_top he z) T hT hp main, confined (F.original_top he z) T hT hp main⟩⟩

variable (x : Call F hd k) (t : Ticket.Top x) (f : F.ShortAnswers (rules r))

theorem transcript :
    let q := rules r
    let p := (equations he T hT hp main).run x t
    ((∀ y ∈ p.requests f, y.val.Good (f y)) → t.job.Good (p.run f)) ∧
    p.localCost f ≤ q.prices.work.eval (2 ^ (d ^ 4)) j.measure ∧
    (p.requests f).length ≤ q.prices.calls.eval (Scales.mk d).P j.measure ∧
    ∀ y ∈ p.requests f, y.val.J.logIndex ≤ F.topLog ∧
      y.val.measure ≤ q.prices.bits.eval (Scales.mk d).P j.measure := by
  let D := equations (hd := hd) (k := k) he T hT hp main
  obtain ⟨hw, hc⟩ := D.priced x t f
  exact ⟨D.valid x t f, hw, hc, fun y hy =>
    ⟨EquationTop.index_bound (D.run x t) (confined he T hT hp main x t) f y hy, y.property.bits⟩⟩

theorem paid (cost : F.Request (rules r) → ℕ) (unit : Monomial)
    (bound : ∀ y, cost y ≤ unit.eval (2 ^ (d ^ 4)) y.val.measure) :
    let q := rules r
    let p := (equations he T hT hp main).run x t
    p.totalCost f cost ≤ (q.prices.work.plus (q.prices.calls.asWork.product
      (unit.substitute q.prices.bits.asWork))).eval (2 ^ (d ^ 4)) j.measure :=
  (equations he T hT hp main).total x t f cost unit bound

#print axioms GI.Quartic.old_work_le
#print axioms GI.Quartic.old_eval_le
#print axioms Frame.Quartic.affine_price
#print axioms Frame.Quartic.confined_affine
#print axioms Frame.Quartic.ofPrincipal
#print axioms EquationTop.index_bound
#print axioms EquationTop.within
#print axioms EquationTop.total
#print axioms Ticket.quartic_correct
#print axioms Ticket.quartic_priced
#print axioms Ticket.quartic_confined
#print axioms Frame.Quartic.Top.support
#print axioms equations
#print axioms confined
#print axioms uniform
#print axioms doubled
#print axioms transcript
#print axioms paid

end GI.Verification.QuarticTopAudit
