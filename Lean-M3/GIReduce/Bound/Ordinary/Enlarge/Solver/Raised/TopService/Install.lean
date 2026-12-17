import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import GITheory.FPT.Local
import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.TopService
import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.Schedule

/-!
# Including top-only equations in a raised plan

Pool the top tariff with the existing residual allowance once. The
domain, depth and ordinary table rates do not change. The same family
of coordinate data serves both the original and doubled frames.
-/

namespace GI.Faithful.Ordinary.Frame.Raised.TopService

open GI.Bound GI.Simple GI.Height GI.Faithful.Inflated
open GI.Faithful.Ordinary.Elementary.Completion GI.Vector.Affine.Frame.Coordinate

variable {d k e L : ℕ} {j u : Internal d} {R : Frame j} {F : Frame u}
    {p : Monomial} {c q : Rules} {hd : 5 ≤ d} {α : Type}

theorem trace (h : R.Raised F p e) (hc : RulesWithin j (budget q p e) c)
    (f : R.ShortAnswers c) (t : F.ShortProgram q α) (ht : Confined t) :
    ∃ g : F.ShortAnswers q,
      ((promote h hc t ht).requests f).map Subtype.val = (t.requests g).map Subtype.val ∧
      ∀ z ∈ t.requests g, z.val.J.logIndex ≤ F.topLog := by
  obtain ⟨g, hg⟩ := answers h hc f
  refine ⟨g, ?_⟩
  induction t with
  | done => exact ⟨rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
  | charge _ t ih => exact ih ht
  | ask z k ih =>
    let w := send h hc z ht.1
    obtain ⟨he, hi⟩ := ih (f w) (ht.2 (f w))
    simp only [promote, Query.requests, List.map_cons, hg z ht.1]
    refine ⟨congrArg (List.cons z.val) he, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ht.1
    exact hi y hy

variable (t : Plan) (m : Monomial) (b : ℕ)

noncomputable def allowance := rules (copySize.substitute t.domain) t.depth t.rates m b

noncomputable def provision : Plan := {t with other := t.other.pool (allowance t m b)}

theorem sized (h : t.Sized) : (provision t m b).Sized := h

theorem retained (j : Internal d) :
    RulesWithin j t.other (provision t m b).rules :=
  (RulesWithin.left j t.other (allowance t m b)).trans ((provision t m b).other_within j)

variable (main : GI.CFSG.Factors) (aux : SpanService)
    (T : Tables.Reduction t.rates d) (hT : T.Correct) (hp : T.Priced)
    (A : ∀ {u : Internal d} (F : Frame u), F.Exact → Ticket.Models F hd k main.aut L m)

noncomputable def install (ord : ExceptionalOrder.{0} d t.a) (est : OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (aff : AffineSolver d k) (ha : aff.Priced t.b) :
    (provision t m b).Services hd k where
  order := ord
  models := main
  estimates := est
  tables := T
  correct := hT
  priced := hp
  affine := aff
  bounded := ha
  top := by
    intro j u R F _ he h
    let tc := allowance t m b
    have hu := (RulesWithin.right j t.other tc).trans ((provision t m b).other_within j)
    apply (ofModels h hu he T hT hp main aux (A F he)).widen
    · exact (Nat.le_add_left _ (t.other.prices.work.eval (Scales.mk d).F j.measure)).trans
        (Monomial.plus_eval _ _ (Scales.mk d).F_pos ((by decide : 2 ≤ 16).trans j.min_measure))
    exact (Nat.le_add_left _ (t.other.prices.calls.eval (Scales.mk d).P j.measure)).trans
      (Monomial.plus_eval _ _ (Scales.mk d).P_pos ((by decide : 2 ≤ 16).trans j.min_measure))

end GI.Faithful.Ordinary.Frame.Raised.TopService
