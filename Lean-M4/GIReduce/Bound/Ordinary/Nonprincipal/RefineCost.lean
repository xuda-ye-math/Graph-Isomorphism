import GIReduce.Bound.Ordinary.Nonprincipal.Refine

/-!
# Resource preservation when substituting the nonprincipal solver

The one possible preliminary question inherits its parent's module
order. The ordinary questions contribute the neutral factor. The
length and work bounds apply even if earlier answers are invalid.
-/

open scoped GI.Vector.Affine.Job.Seed.DirectTables

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Completion

open GI.Bound GI.Tables GI.Vector.Affine
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k a : ℕ} {j : Internal d} {F : Ordinary.Frame j} {hd : 5 ≤ d}
    {c : Rules} {r : Rates}

namespace Orbit

variable (x : Call F hd k) (ha : ¬ x.request.task.topOnly F)
    (w : x.request.task.leaf.job.Seed)
    (hn : ¬ Principal x.request.task.leaf.frame.action x.request.task.leaf.job.f)
    (f : Answers F hd c k) (p : Query
      (Task.OrbitTicket.Reply (F := F) (c := c) (G := x.request.task.OrbitCover F w))
      x.request.task.Reply)

theorem sent :
    (p.substitute (submit x ha w hn)).requests f =
      (p.requests (read x ha w hn f)).map (send x ha w hn) := by
  rw [Query.requests_substitute,submit_run]
  induction p.requests (read x ha w hn f) with
  | nil => rfl
  | cons u l ih => rw [List.flatMap_cons,submit_trace,ih]; rfl

theorem sent_cost : (p.substitute (submit x ha w hn)).localCost f =
    p.localCost (read x ha w hn f) := by
  rw [Query.localCost_substitute,submit_run]
  simp [submit_cost]

theorem short_product (l : List (x.request.task.OrbitQuestion F w)) (hl : l.length ≤ 1) :
    (l.map (fun _ => x.order)).prod ≤ x.order := by
  cases l with
  | nil => exact Nat.card_pos
  | cons y l =>
    rw [List.length_cons] at hl
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this]

end Orbit

namespace Active

variable (he : F.Exact) (H : OrbitSolver.Support c r a j) (T : Tables.Reduction r d)
    (h : Simple.ExceptionalAut.{0} d a) (f : Orbit.Answers F hd c k)

theorem refineOrbit_product (t : Active F hd c k) :
    (((t.refineOrbit he H T h).requests f).map Orbit.order).prod ≤ t.order := by
  cases t with
  | ordinary u => exact le_rfl
  | linear x ha v hv hv' hv'' => exact (Nat.mul_one _).le
  | perfect x ha w hn =>
    rw [refineOrbit,Orbit.sent,Task.runNonprincipal_trace]
    simp only [List.map_append,List.map_map,List.prod_append,Function.comp_def,Orbit.send,
      Orbit.order,Active.order]
    rw [show ((_ : List (F.Request c)).map (fun _ => (1 : ℕ))).prod = 1 from by simp,Nat.one_mul]
    exact Orbit.short_product x w _ (x.request.task.orbitSecond_count F w _ _)

theorem refineOrbit_priced (hp : T.Priced) (t : Active F hd c k) :
    (t.refineOrbit he H T h).localCost f ≤
      (OrbitSolver.combinedWork r a).eval (Scales.mk d).F j.measure ∧
    ((t.refineOrbit he H T h).requests f).length ≤
      (OrbitSolver.combinedCalls r a).eval (Scales.mk d).P j.measure := by
  have hc : 1 ≤ (OrbitSolver.combinedCalls r a).eval (Scales.mk d).P j.measure :=
    Monomial.pos _ (Scales.mk d).P_pos ((by decide : 1 ≤ 16).trans j.min_measure)
  cases t with
  | ordinary _ => exact ⟨Nat.zero_le _,hc⟩
  | linear => exact ⟨Nat.zero_le _,hc⟩
  | perfect x ha w hn =>
    rw [refineOrbit,Orbit.sent_cost,Orbit.sent,List.length_map]
    exact x.request.task.runNonprincipal_priced F w hn ha x.inside he H T h (Orbit.read x ha w hn f) hp

theorem refineOrbit_sub_product {α : Type} (p : Tree F hd c k α) :
    (((p.substitute (refineOrbit he H T h)).requests f).map Orbit.order).prod ≤
      ((p.requests (Query.induced (refineOrbit he H T h) f)).map order).prod := by
  rw [Query.requests_substitute]
  induction p.requests (Query.induced (refineOrbit he H T h) f) with
  | nil => exact le_rfl
  | cons t l ih =>
    rw [List.flatMap_cons,List.map_append,List.prod_append,List.map_cons,List.prod_cons]
    exact Nat.mul_le_mul (refineOrbit_product he H T h f t) ih

end Active
end GI.Faithful.Ordinary.Elementary.Completion
