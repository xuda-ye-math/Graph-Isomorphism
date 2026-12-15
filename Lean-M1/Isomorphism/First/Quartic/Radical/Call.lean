import Isomorphism.First.Quartic.Radical.Capacity
import Isomorphism.First.Caller.Active.Run
import GIMachine.First.Quartic.Radical.Rows
import GIMachine.First.Quartic.Radical.Shared
import GIMachine.First.Quartic.LabelScheme.Profile

/-!
# One transitive call as a labelled scheme

The ambient presentation carries the auxiliary identities in its
logical base only. The physical input uses the original packet, and
the same scoped numbering serves both row and point actions.
-/

noncomputable section

namespace GI.Quartic.Table.Transitive

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Quartic GI.Tables
open GI.Tables.Fixed.Quartic.Labels (policy kernel)

structure Call (r : Rates) where
  j : Lower.Case r
  k : ℕ
  τ : j.Action k
  gate : j.Gate j.z.base τ
  c : j.Grid k
  pos : 1 ≤ k
  transitive : ∀ b, ∃ u, τ.act ⟨0,pos⟩ u = b
  rows : k ≤ j.size ^ 4
  small : SmallCells j.w.p c

namespace Call

variable {r : Rates} (v : Call r)

abbrev start : Fin v.k := ⟨0,v.pos⟩
abbrev U := Fixed.Quartic.width v.j.d
abbrev m := (Layers.Quartic.marks r v.j.hd v.j.x).m
abbrev n := (v.U + 1) * (Layers.Quartic.marks r v.j.hd v.j.x).n
abbrev ρ := Layers.Quartic.points r v.j.hd v.j.x
abbrev P := Layers.Quartic.layer r v.j.hd v.j.x
abbrev R := v.j.scope.base
abbrev rate := Fixed.Quartic.baseRates r v.j.d
abbrev hd : 1 ≤ v.j.d := (by decide : 1 ≤ 5).trans v.j.hd
abbrev side := Label.Orbit.rows v.j.scope v.τ v.start
abbrev mode := policy v.j.hd v.j.z v.j.proj
abbrev hn := Fixed.Quartic.Labels.rows v.j.hd v.j.z
abbrev hb : v.ρ.toPerm.ker ≤ v.τ.toPerm.ker := (kernel v.j.hd v.j.z v.j.proj).le.trans v.gate
abbrev z := Label.Orbit.problem v.j.scope v.τ v.start v.hb

abbrev built := v.z.build v.j.scope v.rate v.j.t v.side v.side v.mode (Label.Orbit.active v.hn)
abbrev plan := v.built.plan
abbrev command := Label.Orbit.transitive v.j.scope v.rate v.j.t v.hd v.τ v.start v.hn
  v.mode v.hb v.c

def B : Active.Base where
  G := v.j.w.baseGroup
  d := v.j.d
  hd := v.hd
  p := v.j.w.p
  R := v.j.extended
  W := v.j.R
  same := rfl
  padding := ⟨_,rfl⟩
  r := v.rate
  t := v.j.t
  f := v.j.g
  valid := v.j.valid
  N := v.j.d + v.j.d * v.j.w.p + 1 + allowance v.j
  room := Nat.le_add_right _ _

def D : Active.Domain where
  B := v.B
  H := v.j.x.acting
  S := v.j.scope

def input := (Layers.Quartic.headerSpec r).input v.j.hd v.j.x v.τ v.c
def original := Orbits.bits v.j.w v.j.h v.j.hf
def paired := First.Labels.pair v.original v.input
def withCount (h : ℕ) := Codec.nat.put h ++ v.paired

def output := v.j.answer (v.command.run v.j.g)
def log : List v.B.Request := v.command.requests v.j.g

end Call

end GI.Quartic.Table.Transitive
