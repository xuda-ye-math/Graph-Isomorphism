import GITheory.FPT.Classification
import GITheory.FPT.Local
import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.TopService.Install
import GIReduce.Bound.Ordinary.TopPrincipal.Orbit.Reduced

/-!
# Raised services after the short packet tests

An installation needs local engines only on the exact current frames
arising at the prescribed depth and size. The packet tests restrict
the remaining geometric obligation to children of large dimension
whose scalar quotient is large and whose full letter packet exceeds
the allowed size or subgroup index.
-/

namespace GI.Faithful.Ordinary.Frame.Raised.TopService

open GI.Bound GI.Simple GI.Height GI.Faithful.Inflated
open GI.Faithful.Ordinary.Elementary.Completion GI.Vector.Affine.Frame.Coordinate

variable {d k L : ℕ} {hd : 5 ≤ d} (t : Plan) (a : ℕ) (m : Monomial)

def engineAllowance := engineRules (copySize.substitute t.domain) t.depth t.rates a m

def reserve : Plan := {t with other := t.other.pool (engineAllowance t a m)}

theorem reserve_sized (h : t.Sized) : (reserve t a m).Sized := h

theorem reserve_retained (j : Internal d) :
    RulesWithin j t.other (reserve t a m).rules :=
  (RulesWithin.left j t.other (engineAllowance t a m)).trans ((reserve t a m).other_within j)

theorem reserve_engine (j : Internal d) :
    RulesWithin j (engineAllowance t a m) (reserve t a m).rules :=
  (RulesWithin.right j t.other (engineAllowance t a m)).trans ((reserve t a m).other_within j)

variable {a m} (main : GI.CFSG.Factors) (T : Tables.Reduction t.rates d)
    (hT : T.Correct) (hp : T.Priced) (ord : ExceptionalOrder.{0} d t.a)
    (est : OuterBudget.EstimatesAt GI.CFSG.Scale.floor) (aff : AffineSolver d k) (ha : aff.Priced t.b)
    (aut : ExceptionalAut.{0} d a)

noncomputable def installPlans
    (A : ∀ {j u : Internal d} (R : Frame j) (F : Frame u),
      R.Exact → F.Exact → R.Raised F (copySize.substitute t.domain) t.depth →
      Ticket.ReachedPlans F hd k aut L m) :
    (reserve t a m).Services hd k where
  order := ord
  models := main
  estimates := est
  tables := T
  correct := hT
  priced := hp
  affine := aff
  bounded := ha
  top := by
    intro j u R F hr he h
    apply (ofPlans h (reserve_engine t a m j) he T hT hp aut (A R F hr he h)).widen
    · exact (Nat.le_add_left _ (t.other.prices.work.eval (Scales.mk d).F j.measure)).trans
        (Monomial.plus_eval _ _ (Scales.mk d).F_pos ((by decide : 2 ≤ 16).trans j.min_measure))
    exact (Nat.le_add_left _ (t.other.prices.calls.eval (Scales.mk d).P j.measure)).trans
      (Monomial.plus_eval _ _ (Scales.mk d).P_pos ((by decide : 2 ≤ 16).trans j.min_measure))

variable {l : ℕ} {v : Monomial}

noncomputable def installShort
    (H : ∀ {j u : Internal d} (R : Frame j) (F : Frame u),
      R.Exact → F.Exact → R.Raised F (copySize.substitute t.domain) t.depth →
      Ticket.ShortFrames F hd k aut l v) :
    (reserve t a (TopPrincipal.Projected.priceBoth a l ⟨0,0⟩ v)).Services hd k :=
  installPlans t main T hT hp ord est aff ha aut
    (fun R F hr he h => Ticket.shortPlans (H R F hr he h))

noncomputable def installSlots (aux : SpanService) (b : ℕ)
    (M : ∀ {j u : Internal d} (R : Frame j) (F : Frame u),
      R.Exact → F.Exact → R.Raised F (copySize.substitute t.domain) t.depth →
      Ticket.SlotModels F hd k aut l m v) :
    (reserve t a (Ticket.longPrice a l m v b)).Services hd k :=
  installPlans t main T hT hp ord est aff ha aut
    (fun R F hr he h => Ticket.useSlotModels main aux b (M R F hr he h))

end GI.Faithful.Ordinary.Frame.Raised.TopService
