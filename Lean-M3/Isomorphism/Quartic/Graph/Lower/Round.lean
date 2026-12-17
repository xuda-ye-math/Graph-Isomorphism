import Isomorphism.Quartic.Graph.Lower.Stages
import Isomorphism.First.Quartic.LowerOps.Wire

/-!
# The exact jobs of one abelian chief stage

An ordered pair of parents selects one transporter. Each successful
alignment makes one conjugation-table query per transversal element.
Unreachable pairs have no requests. After the batch, the original
continuation is called once more on the parent table.
-/

namespace GI.Quartic.Table.Lower

open GI.Graph.FirstPlans.Frame.Layers.Quartic.LowerOps
open GI.RAM GI.RAM.First.Affine GI.Tables GI.Tables.Fixed
open GI.RAM.First.Quartic.LowerOps (conditions)

structure Round (r : Rates) where
  j : Case r
  B : Node j.image
  U : Node j.image
  chief : ChiefStep B.group U.group
  solvable : Group.IsSolvable U.group
  small : Nat.card U.group ≤ j.t.measure j.R ^ 14
  xs : j.Path
  fits : j.Fits B (visible U :: xs)
  n : ℕ
  ρ : j.Action n
  ker : j.Gate B ρ
  c : j.Grid n
  pos : 1 ≤ n
  rows : n ≤ j.size ^ 4
  compact : SmallCells j.w.p c
  D : j.At U
  short : j.Short D

namespace Round

variable {r : Rates} (a : Round r)

abbrev z := job a.j a.B a.U a.chief a.small a.ρ a.c
abbrev Parent := Fin a.z.p.count
abbrev Index := a.z.L.Index
abbrev Reply := Answer a.j.x.acting
abbrev Q := a.j.Inner.Request a.j.extended a.j.t
abbrev cmd (α : Type) := Cmd a.j.extended a.j.Inner a.j.t α
abbrev input (H : Header r) := a.j.layer H a.B (visible a.U :: a.xs) a.ρ a.c

local instance membership : DecidablePred (· ∈ a.z.B) := a.z.A.membership a.j.scope

local instance abelian : IsMulCommutative (ChiefStep.sectionGroup a.z.B a.z.U) :=
  (Pull.abelian (imageProjection a.j).project (imageProjection a.j).onto).mpr
    (a.B.chief_abelian a.U a.chief a.solvable)

theorem conj_kernel : a.j.Gate a.U a.z.conj := a.z.L.kernel

def trial (b : a.Parent) (u : a.j.x.acting) (i : a.Index) : a.cmd a.Reply :=
  a.z.p.trial a.j.scope a.j.Inner a.j.t ((by decide : 1 ≤ 5).trans a.j.hd)
    a.z.L b a.c u (a.D a.z.conj a.conj_kernel) i

def pair (b : a.Parent) (u : a.j.x.acting) : a.cmd a.Reply :=
  a.j.scope.gather (a.trial b u)

def align (b e : a.Parent) := transporter a.j.scope.base a.z.p.action b e

def cell (b e : a.Parent) : a.cmd a.Reply := a.z.p.align a.j.scope a.pair b e

def sweep : a.cmd (a.j.Grid a.z.p.count) := a.z.p.advance a.j.scope a.pair

def parents := a.sweep.run a.j.g

def last : a.cmd a.Reply := a.D a.z.p.action a.z.p.kernel a.parents

def full : a.cmd a.Reply :=
  a.j.descend (.one a.chief) a.solvable a.D a.ρ a.ker a.c

def setup := Factor.setup a.j.size * a.j.size ^ a.j.Inner.operation

theorem full_eq : a.full = .charge a.setup
    (a.sweep.bind (a.D a.z.p.action a.z.p.kernel)) := rfl

theorem full_run : a.full.run a.j.g = a.last.run a.j.g := by
  rw [full_eq, Query.run, Query.run_bind]
  rfl

theorem full_requests :
    a.full.requests a.j.g = a.sweep.requests a.j.g ++ a.last.requests a.j.g := by
  rw [full_eq, Query.requests, Query.requests_bind]
  rfl

theorem full_cost : a.full.localCost a.j.g =
    a.setup + (a.sweep.localCost a.j.g + a.last.localCost a.j.g) := by
  rw [full_eq, Query.localCost, Query.localCost_bind]
  rfl

theorem setup_pos : 1 ≤ a.setup := by
  have h : 0 < a.j.size := lt_of_lt_of_le (by decide) (a.j.t.min_measure a.j.extended)
  exact Nat.mul_pos (Nat.pow_pos h) (Nat.pow_pos h)

theorem parent_small : SmallCells a.j.w.p a.parents :=
  a.z.p.advance_compact a.j.scope a.pair a.j.g
    (fun _ _ => a.j.scope.gather_compact _ a.j.g)

theorem parent_entry (b e : a.Parent) : a.parents b e = (a.cell b e).run a.j.g :=
  matrix_apply _ _ _ _

theorem labels_bound : a.z.reps.length ≤ a.j.size ^ 4 := by
  have h : a.z.reps.length ≤ a.j.t.measure a.j.R ^ 14 := by
    rw [Transversal.Job.reps, Transversal.Job.L, Factor.count,
      Pull.order (imageProjection a.j).project (imageProjection a.j).onto,
      ← a.B.width_exact a.U a.chief.strict.le]
    exact (a.B.width_le_card a.U a.chief.strict.le).trans a.small
  exact (h.trans a.j.enlarged).trans (Nat.le_self_pow (by decide) _)

end Round

end GI.Quartic.Table.Lower
