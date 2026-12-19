import GIMachine.Auxiliary.SingleExponential.Central.Slot
import GIMachine.Auxiliary.SingleExponential.Central.Tags

/-!
# Subgroup frames for the complement recursion

All frames retain the original projective action. A map of groups
identifies each new label with its original label on the same tape,
so the original matrix query can be reused at any depth.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open Elimination Module ExtensionRows

open Central GI.Service Layers

structure Node where
  q : Input
  v : Atom.View
  [finite : Finite v.G]
  f : v.G →* q.v.G
  degree : v.n = q.v.n
  same : ∀ g, (Codec.permutation _).put (v.act g) = (Codec.permutation _).put (q.v.act (f g))
  series : Forest.Series v.G
  s : List v.G
  top : listGroup s = ⊤
  short : s.length ≤ v.n ^ 2

attribute [instance] Node.finite

namespace Node

variable (p : Node)

abbrev rank := GI.Height.mass p.v.G

abbrev points := p.s.map p.v.act

theorem bound : p.rank ≤ 256 * p.v.n := Layers.mass_bound p.v

def initial (q : Input) (H : Subgroup q.v.G) (hs : Forest.Series H)
    (s : List H) (ht : listGroup s = ⊤) : Node where
  q := q
  v := q.v.restrict H
  finite := inferInstanceAs (Finite H)
  f := H.subtype
  degree := rfl
  same _ := rfl
  series := hs
  s := (q.v.restrict H).D.reduce s
  top := ((q.v.restrict H).D.reduce_eq s).trans ht
  short := by
    have h := (q.v.restrict H).D.reduce_bound s
    rwa [(q.v.restrict H).size] at h

structure Reply where
  r : Realization p.q.D p.f
  a : Axes r.I
  bound : Nat.card r.I ≤ 2 ^ p.rank

abbrev Reply.table {p : Node} (r : Reply p) : Table where
  q := p.q
  v := p.v
  f := p.f
  r := r.r
  a := r.a

def unit (h : Subsingleton p.v.G) : Reply p where
  r := {
    I := Unit
    lift := 1
    down := by
      apply MonoidHom.ext
      intro g
      rw [h.elim g 1,map_one,map_one] }
  a := Axes.unit
  bound := by
    change Nat.card Unit ≤ _
    rw [Nat.card_eq_fintype_card,Fintype.card_unit]
    exact Nat.one_le_pow _ _ (by decide)

structure Branch where
  p : Node
  active : Nontrivial p.v.G

namespace Branch

variable (b : Branch)

abbrev u : Layers.Seed where
  v := b.p.v
  nontrivial := b.active
  s := b.p.s
  series := b.p.series
  top := b.p.top

abbrev child : Node where
  q := b.p.q
  v := b.u.next
  finite := inferInstanceAs (Finite b.u.layer.K)
  f := b.p.f.comp b.u.layer.K.subtype
  degree := b.p.degree
  same x := b.p.same x.val
  series := b.u.next_series
  s := b.u.short
  top := b.u.short_top
  short := b.u.short_bound

theorem drop : b.child.rank < b.p.rank := by
  have : Nonempty b.u.layer.I := b.u.layer.inhabited
  have t := b.u.layer.budget
  have h : 0 < Nat.card b.u.layer.I * (b.u.layer.n + 1) :=
    Nat.mul_pos Nat.card_pos (Nat.succ_pos _)
  exact (Nat.lt_add_of_pos_left h).trans_le t

end Branch
end Node

end GI.RAM.Auxiliary.SingleExponential.Lifts
