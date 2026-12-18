import GIReduce.Bound.Ordinary.Nonprincipal.RefineCost
import GIReduce.Bound.Ordinary.Nonprincipal.Realize.Budget

/-!
# The completed path with only linear and preliminary residuals

The active nonprincipal calls are expanded on the actual path. Every
remaining nonordinary request is either a nonzero linear transport
or the normalized preliminary problem of one perfect seed.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Completion.Orbit

open GI.Bound GI.Tables

variable {d a b k : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Ordinary.Frame j}
    {c q : Rules} {r : Rates} {u v : Monomial} {ord : Simple.ExceptionalOrder.{0} d a}
    (he : F.Exact) (s : Matching.Kit c q r j a b) (e : ℕ) (h : Fits F hd c ord)
    (aut : Simple.ExceptionalAut.{0} d a) (A : Ticket.Principal F hd q c.index)
    (H : OrbitSolver.Support q r a j)

def weight : Orbit F hd q k → ℕ
  | .ordinary _ => 0
  | .linear .. | .preliminary .. => 1

theorem threshold (l : List (Orbit F hd q k)) :
    2 ^ ((l.map weight).sum * (d+2+Nat.clog 2 (j.single hd).measure)^k) ≤
      (l.map order).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.prod_cons,Nat.add_mul,pow_add]
    apply Nat.mul_le_mul _ ih
    cases x with
    | ordinary => simp [weight,order]
    | linear z _ _ _ _ _ | preliminary z _ _ _ _ =>
      rw [weight,Nat.one_mul]
      exact z.request.task.large.le.trans_eq z.request.task.order.symm

def run : Tree F hd q c.index j.Reply :=
  (Refined.run he s e h aut A).substitute (Active.refineOrbit he H s.service aut)

variable (f : Answers F hd q c.index)

def previous : Active.Answers F hd q c.index :=
  Query.induced (Active.refineOrbit he H s.service aut) f

theorem correct (hA : Ticket.Correct A (previous he s aut H f))
    (hf : ∀ y ∈ (run he s e h aut A H).requests f, Good y (f y)) :
    j.Good ((run he s e h aut A H).run f) := by
  rw [run,Query.run_substitute]
  rw [run,Query.requests_substitute] at hf
  apply Refined.correct he s e h aut A (previous he s aut H f) hA
  intro x hx
  exact Active.refineOrbit_good he H s.service aut f s.correct s.priced x
    fun y hy => hf y (List.mem_flatMap.mpr ⟨x,hx,hy⟩)

theorem product :
    (((run he s e h aut A H).requests f).map order).prod ≤ Nat.card F.project.range :=
  (Active.refineOrbit_sub_product he H s.service aut f _).trans
    (Refined.product he s e h aut A (previous he s aut H f))

theorem count :
    (((run he s e h aut A H).requests f).map weight).sum *
        (d+2+Nat.clog 2 (j.single hd).measure)^c.index ≤
      Nat.log 2 (Nat.card F.project.range) :=
  Nat.le_log_of_pow_le (by decide) ((threshold _).trans (product he s e h aut A H f))

def work (a b e : ℕ) (r : Rates) (u v : Monomial) :=
  (Refined.work a b e r u).plus
    ((Refined.visits a r v).asWork.product (OrbitSolver.combinedWork r a))

def visits (a : ℕ) (r : Rates) (v : Monomial) :=
  (Refined.visits a r v).product (OrbitSolver.combinedCalls r a)

theorem priced (hA : Ticket.Priced A (previous he s aut H f) u v) :
    (run he s e h aut A H).localCost f ≤ (work a b e r u v).eval (Scales.mk d).F j.measure ∧
    ((run he s e h aut A H).requests f).length ≤ (visits a r v).eval (Scales.mk d).P j.measure := by
  obtain ⟨hw,hc⟩ := Refined.priced he s e h aut A (previous he s aut H f) hA
  have hk := Active.refineOrbit_priced he H s.service aut f s.priced
  rw [run,Query.localCost_substitute,Query.requests_substitute]
  constructor
  · apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos
      ((by decide : 2 ≤ 16).trans j.min_measure))
    rw [Monomial.product_eval]
    apply Nat.add_le_add hw
    apply le_trans (Query.map_sum_le _ _ _ (fun x _ => (hk x).1))
    exact Nat.mul_le_mul_right _ (hc.trans ((Refined.visits a r v).work_eval (sc := Scales.mk d)
      ((by decide : 2 ≤ 5).trans hd) _))
  · rw [visits,Monomial.product_eval]
    apply le_trans (Query.flatMap_length_le _ _ _ (fun x _ => (hk x).2))
    exact Nat.mul_le_mul_right _ hc

end GI.Faithful.Ordinary.Elementary.Completion.Orbit
