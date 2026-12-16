import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.TopService.Install

/-!
# Audit of top-only affine transport

Compare the actual request packets before and after promotion. Check
the affine answer by expanding it to the underlying cocycle equation,
and require both cost bounds without assuming anything of the replies.
-/

namespace GI.Verify.RaisedTopService

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Raised GI.Faithful.Ordinary.Elementary
open GI.Faithful.Ordinary.Elementary.Completion GI.Vector.Affine.Frame.Coordinate
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d e k b L : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p m : Monomial} {c q : Rules} {hd : 5 ≤ d} {r : Tables.Rates}
    (h : R.Raised F p e) (f : R.ShortAnswers c)

theorem unchanged {α : Type} (t : F.ShortProgram q α) (ht : TopService.Confined t)
    (hc : RulesWithin j (TopService.budget q p e) c) (hz : R.topLog = 0) :
    let y := TopService.promote h hc t ht
    (∃ g : F.ShortAnswers q, (y.requests f).map Subtype.val = (t.requests g).map Subtype.val ∧
      ∀ z ∈ t.requests g, z.val.J.logIndex ≤ (d+2+Nat.clog 2 j.measure)^e) ∧
    (∃ g : F.ShortAnswers q, y.run f = t.run g ∧ y.localCost f = t.localCost g ∧
      (y.requests f).length = (t.requests g).length ∧
      ((∀ z ∈ y.requests f, z.val.Good (f z)) → ∀ z ∈ t.requests g, z.val.Good (g z))) := by
  obtain ⟨g, he, hi⟩ := TopService.trace h hc f t ht
  exact ⟨⟨g, he, fun z hm => (hi z hm).trans (h.initial hz)⟩, TopService.simulate h hc f t ht⟩

theorem transport (hc : RulesWithin j (TopService.rules p e r m b) c)
    (he : F.Exact) (T : Tables.Reduction r d) (hT : T.Correct) (hp : T.Priced)
    (main : GI.CFSG.Factors) (aux : SpanService)
    (A : Ticket.Models F hd k main.aut L m) (x : Call F hd k) (t : Ticket.Top x) :
    let S := TopService.ofModels h hc he T hT hp main aux A
    let y := S.run x t
    let rates := (TopService.rules p e r m b).prices
    y.localCost f ≤ rates.work.eval (Scales.mk d).F j.measure ∧
      (y.requests f).length ≤ rates.calls.eval (Scales.mk d).P j.measure ∧
      ((∀ z ∈ y.requests f, z.val.Good (f z)) →
        (GeneratorCoset.interpret (y.run f)).solutions =
          {g | x.request.task.leaf.job.f (t.lift g) = x.request.task.leaf.job.target} ∧
        ∀ z, y.run f = some z → z.generators.length ≤ F.degree * F.degree) := by
  let S := TopService.ofModels h hc he T hT hp main aux A
  refine ⟨(S.priced x t f).1, (S.priced x t f).2, ?_⟩
  intro hf
  have hv := S.valid x t f hf
  refine ⟨hv.1, ?_⟩
  simpa only [Nat.card_fin] using hv.2

#print axioms TopService.promote
#print axioms TopService.simulate
#print axioms TopService.ofConfined
#print axioms TopService.Confined.table
#print axioms TopService.confined
#print axioms TopService.affine_valid
#print axioms TopService.affine_priced
#print axioms TopService.ofPlans
#print axioms TopService.ofModels
#print axioms TopService.install
#print axioms TopService.retained
#print axioms unchanged
#print axioms transport

end GI.Verify.RaisedTopService
