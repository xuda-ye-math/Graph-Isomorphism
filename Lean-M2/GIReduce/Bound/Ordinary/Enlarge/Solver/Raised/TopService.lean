import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.TopService.Local
import GIReduce.Bound.Ordinary.TopPrincipal.Stabilize.Plan

/-!
# Top-only affine transport after a primitive extension

The root interpreter needs the current measure and the accumulated
top order. It uses neither recursive callbacks nor a bridge on
arbitrary short requests. The geometric specialization takes local
coordinate data only on the actual output of the restriction chain.
-/

namespace GI.Faithful.Ordinary.Frame.Raised.TopService

open GI.Bound GI.Tables GI.Simple GI.Faithful.Ordinary.Elementary.Completion
open GI.Vector.Affine.Frame.Coordinate

variable {d e a k L b : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p m : Monomial} {c q : Rules} {hd : 5 ≤ d} {r : Rates}

/-- Only the proof that the local index fits is needed to move a dialogue.
In particular, the code does not test whether the original top is trivial. -/
def ofConfined (h : R.Raised F p e) (hc : RulesWithin j (budget q p e) c)
    (D : F.EquationTop hd k q q.prices.work q.prices.calls)
    (hs : ∀ x t, Confined (D.run x t)) :
    TopService R F c hd k ((budget q p e).prices.work.eval (Scales.mk d).F j.measure)
      ((budget q p e).prices.calls.eval (Scales.mk d).P j.measure) where
  run x t := promote h hc (D.run x t) (hs x t)
  valid x t f hf := by
    obtain ⟨g, hr, _, _, hv⟩ := simulate h hc f (D.run x t) (hs x t)
    rw [hr]
    exact D.valid x t g (hv hf)
  priced x t f := by
    obtain ⟨g, _, hw, hl, _⟩ := simulate h hc f (D.run x t) (hs x t)
    rw [hw, hl]
    have hm := h.measure.trans (p.work_eval (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) _)
    obtain ⟨wu, cu⟩ := D.priced x t g
    change _ ≤ (q.prices.work.substitute p.asWork).eval _ _ ∧
      _ ≤ (q.prices.calls.substitute p).eval _ _
    rw [Monomial.substitute_eval, Monomial.substitute_eval]
    exact ⟨wu.trans (q.prices.work.mono_size _ hm), cu.trans (q.prices.calls.mono_size _ h.measure)⟩

def engineRules (p : Monomial) (e : ℕ) (r : Rates) (a : ℕ) (m : Monomial) :=
  budget (localRules r a m) p e

noncomputable def ofPlans (h : R.Raised F p e)
    (hc : RulesWithin j (engineRules p e r a m) c) (he : F.Exact)
    (T : Tables.Reduction r d) (hT : T.Correct) (hp : T.Priced)
    (aut : ExceptionalAut.{0} d a) (A : Ticket.ReachedPlans F hd k aut L m) :
    TopService R F c hd k ((engineRules p e r a m).prices.work.eval (Scales.mk d).F j.measure)
      ((engineRules p e r a m).prices.calls.eval (Scales.mk d).P j.measure) :=
  ofConfined h hc (equations he T aut A hT hp) (confined he T aut A)

noncomputable def rules (p : Monomial) (e : ℕ) (r : Rates) (m : Monomial) (b : ℕ) :=
  engineRules p e r (max 17408 ((2 * GI.CFSG.rootExponent)^2))
    (TopPrincipal.Fourth.lifted (Ticket.planPrice m b))

/-- Structural specialization using mixed span tests on coordinate labels.
The span service is charged at the tariff of the mixed procedure. -/
noncomputable def ofModels (h : R.Raised F p e)
    (hc : RulesWithin j (rules p e r m b) c) (he : F.Exact)
    (T : Tables.Reduction r d) (hT : T.Correct) (hp : T.Priced)
    (main : GI.CFSG.Factors) (aux : SpanService)
    (A : Ticket.Models F hd k main.aut L m) :
    TopService R F c hd k ((rules p e r m b).prices.work.eval (Scales.mk d).F j.measure)
      ((rules p e r m b).prices.calls.eval (Scales.mk d).P j.measure) :=
  ofPlans h hc he T hT hp main.aut
    (Ticket.fromStabilizers (Ticket.useModels main aux b A))

end GI.Faithful.Ordinary.Frame.Raised.TopService
