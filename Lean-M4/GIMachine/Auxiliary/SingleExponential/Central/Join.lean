import GIMachine.Auxiliary.SingleExponential.Central.Display

/-!
# Returning a realization from the complement

The realized group homomorphism is characterized on the two parts of
the displayed list. The subsequent sift evaluates this very map on the
original generators of the frame.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open Elimination Module ExtensionRows

open Central GI.Service Layers

namespace Node.Branch

variable (b : Branch) (r : b.child.Reply)

abbrev action := b.L.representation b.p.q.D b.p.f r.r.lift r.r.down

def join : b.p.Reply where
  r := {
    I := b.u.Basis × r.r.I
    lift := (b.action r).choose
    down := (b.action r).choose_spec.1 }
  a := b.u.axes.product r.a
  bound := b.L.dimension r.bound

abbrev placed (i : b.u.Index) (t : b.L.Points) :=
  Tensor.two (b.u.localMatrix i ((b.factor i).doubled t),(1 : GL r.r.I b.p.q.K.F))

theorem on_factor (i : b.u.Index) (t : b.L.Points) :
    b.p.q.D.pair ((b.factor i).x t) (b.placed r i t) =
      (b.join r).r.lift (b.L.generator i t) :=
  ((b.action r).choose_spec.2.1 i t).symm

def motion (k : b.L.K) : GL b.u.Basis b.p.q.K.F := b.L.permutation b.p.q.K.F k

abbrev moving (k : b.L.K) := Tensor.two (b.motion k,r.table.small k)

theorem on_complement (k : b.L.K) :
    b.p.q.D.pair (r.table.point k) (b.moving r k) = (b.join r).r.lift k.val := by
  apply Eq.trans _ ((b.action r).choose_spec.2.2 k).symm
  have t := b.p.q.D.tensor_pair (b.motion k)
    (r.table.point k) (r.table.small k)
  exact t.symm.trans (congrArg (b.p.q.D.tensor (b.motion k)) (r.table.pair_small k))

end Node.Branch

namespace Node

def solve (p : Node) : Reply p := by
  classical
  exact if h : Subsingleton p.v.G then p.unit h else
    let b : Branch := ⟨p,not_subsingleton_iff_nontrivial.mp h⟩
    b.join (solve b.child)
termination_by p.rank
decreasing_by exact b.drop

theorem solve_unit (p : Node) (h : Subsingleton p.v.G) : p.solve = p.unit h := by
  rw [solve,dite_eq_left h]

theorem solve_branch (b : Branch) : b.p.solve = b.join b.child.solve := by
  rw [solve,dite_eq_right (not_subsingleton_iff_nontrivial.mpr b.active)]

end Node

end GI.RAM.Auxiliary.SingleExponential.Lifts
