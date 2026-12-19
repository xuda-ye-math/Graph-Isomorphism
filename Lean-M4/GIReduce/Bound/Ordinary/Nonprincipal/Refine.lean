import GIReduce.Bound.Ordinary.Nonprincipal.Trace
import GIReduce.Bound.Ordinary.Elementary.Refined

/-!
# Replacing the active nonprincipal service

Retain ordinary and nonzero linear requests unchanged. Replace each
nonprincipal call by its ordinary dialogue and at most one question
on the normalized synchronized chart of the same call.
-/

open scoped GI.Vector.Affine.Job.Seed.DirectTables

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Completion

open GI.Bound GI.Tables GI.Vector.Affine
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k a : ℕ} {j : Internal d} {F : Ordinary.Frame j} {hd : 5 ≤ d}
    {c : Rules} {r : Rates}

inductive OrbitKind (F : Ordinary.Frame j) (hd : 5 ≤ d) (c : Rules) (k : ℕ)
    (P : ∀ x : Call F hd k, x.request.task.leaf.job.Seed → Type) where
  | ordinary (u : F.Request c)
  | linear (x : Call F hd k) (ha : ¬ x.request.task.topOnly F)
      (v : x.request.task.leaf.frame.V)
      (hv : x.request.task.leaf.job.origin = some v)
      (source : v ≠ 0) (target : x.request.task.leaf.job.target + v ≠ 0)
  | preliminary (x : Call F hd k) (ha : ¬ x.request.task.topOnly F)
      (w : x.request.task.leaf.job.Seed)
      (hn : ¬ Principal x.request.task.leaf.frame.action x.request.task.leaf.job.f)
      (y : P x w)

abbrev Orbit (F : Ordinary.Frame j) (hd : 5 ≤ d) (c : Rules) (k : ℕ) :=
  OrbitKind F hd c k (fun x w => x.request.task.OrbitQuestion F w)

namespace Orbit

abbrev Reply : Orbit F hd c k → Type
  | .ordinary u => u.val.Reply
  | .linear x .. => x.request.task.Reply
  | .preliminary _ _ _ _ y => y.Reply

def Good : (z : Orbit F hd c k) → Reply z → Prop
  | .ordinary u => u.val.Good
  | .linear x .. => x.request.task.Good
  | .preliminary x _ w hn y => fun b =>
    x.request.task.OrbitDirect F w hn y → x.request.task.OrbitGood F w hn y b

def order : Orbit F hd c k → ℕ
  | .ordinary _ => 1
  | .linear x .. | .preliminary x .. => x.order

abbrev Answers (F : Ordinary.Frame j) (hd : 5 ≤ d) (c : Rules) (k : ℕ) :=
  ∀ z : Orbit F hd c k, Reply z

abbrev Tree (F : Ordinary.Frame j) (hd : 5 ≤ d) (c : Rules) (k : ℕ) :=
  Query (fun z : Orbit F hd c k => Reply z)

variable (x : Call F hd k) (ha : ¬ x.request.task.topOnly F)
    (w : x.request.task.leaf.job.Seed)
    (hn : ¬ Principal x.request.task.leaf.frame.action x.request.task.leaf.job.f)

def send : Task.OrbitTicket F c (x.request.task.OrbitCover F w) → Orbit F hd c k
  | .ordinary u => .ordinary u
  | .preliminary y => .preliminary x ha w hn y

def read (f : Answers F hd c k) : x.request.task.OrbitAnswers F w c
  | .ordinary u => f (.ordinary u)
  | .preliminary y => f (.preliminary x ha w hn y)

def submit (u : Task.OrbitTicket F c (x.request.task.OrbitCover F w)) :
    Tree F hd c k u.Reply :=
  match u with
  | .ordinary v => .ask (.ordinary v) .done
  | .preliminary y => .ask (.preliminary x ha w hn y) .done

theorem submit_run (f : Answers F hd c k) :
    Query.induced (submit x ha w hn) f = read x ha w hn f := by
  funext u
  cases u <;> rfl

theorem submit_trace (f : Answers F hd c k) (u : Task.OrbitTicket F c (x.request.task.OrbitCover F w)) :
    (submit x ha w hn u).requests f = [send x ha w hn u] := by
  cases u <;> rfl

theorem submit_cost (f : Answers F hd c k) (u : Task.OrbitTicket F c (x.request.task.OrbitCover F w)) :
    (submit x ha w hn u).localCost f = 0 := by
  cases u <;> rfl

theorem submit_valid (f : Answers F hd c k)
    (u : Task.OrbitTicket F c (x.request.task.OrbitCover F w))
    (hf : Good (send x ha w hn u) (f (send x ha w hn u))) :
    u.Good hn (read x ha w hn f u) := by
  cases u <;> exact hf

end Orbit

namespace Active

variable (he : F.Exact) (H : OrbitSolver.Support c r a j) (T : Tables.Reduction r d)
    (h : Simple.ExceptionalAut.{0} d a) (f : Orbit.Answers F hd c k)

def refineOrbit : (t : Active F hd c k) → Orbit.Tree F hd c k t.Reply
  | .ordinary u => .ask (.ordinary u) .done
  | .linear x ha v hv hv' hv'' => .ask (.linear x ha v hv hv' hv'') .done
  | .perfect x ha w hn =>
    (x.request.task.runNonprincipal F w hn ha x.inside he H T h).substitute
      (Orbit.submit x ha w hn)

theorem refineOrbit_good (ht : T.Correct) (hp : T.Priced) (t : Active F hd c k)
    (hf : ∀ u ∈ (t.refineOrbit he H T h).requests f, Orbit.Good u (f u)) :
    t.Good ((t.refineOrbit he H T h).run f) := by
  cases t with
  | ordinary u => exact hf (.ordinary u) List.mem_cons_self
  | linear x ha v hv hv' hv'' => exact hf (.linear x ha v hv hv' hv'') List.mem_cons_self
  | perfect x ha w hn =>
    rw [refineOrbit,Query.run_substitute,Orbit.submit_run]
    rw [refineOrbit,Query.requests_substitute,Orbit.submit_run] at hf
    apply x.request.task.runNonprincipal_correct F w hn ha x.inside he H T h
      (Orbit.read x ha w hn f) ht hp
    intro u hu
    apply Orbit.submit_valid
    exact hf _ (List.mem_flatMap.mpr ⟨u,hu,by rw [Orbit.submit_trace]; exact List.mem_cons_self⟩)

end Active
end GI.Faithful.Ordinary.Elementary.Completion
