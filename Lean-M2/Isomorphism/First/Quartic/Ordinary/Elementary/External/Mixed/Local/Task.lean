import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Local
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Presentation
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Replay.Peek

/-!
# The actual mixed recursion as an ordered family of jobs
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local

open Formula Image GI.Faithful GI.RAM.ShortRead
open GI.Position GI.Position.Batches.Mixed GI.Primitive Module

/-- All descendants retain the field, the point numbering and the
budget. Position numbers are local to a frame. -/
structure Setup where
  G : Type
  [groupG : Group G]
  [decG : DecidableEq G]
  [finiteG : Finite G]
  ι : Type
  [decLabels : DecidableEq ι]
  P : Type
  [points : Fintype P]
  [decPoints : DecidableEq P]
  F : Type
  [fieldF : Field F]
  [finiteF : Finite F]
  [decF : DecidableEq F]
  p : ℕ
  [prime : Fact p.Prime]
  [base : Algebra (ZMod p) F]
  k : ℕ
  e : Basis (Fin k) (ZMod p) F
  b : ℕ
  v : P ≃ Fin b
  s : ℕ
  ℓ : ℕ
  positive : 0 < ℓ

namespace Setup

attribute [instance] groupG decG finiteG decLabels points decPoints fieldF finiteF decF prime base

variable (S : Setup)

abbrev t := S.ℓ + height S.s
theorem ht : 0 < S.t := Nat.add_pos_left S.positive _

abbrev Job := BoundedNode.{0} S.G S.ι S.P S.F S.t

abbrev rule : CoverRule.{0} S.G S.ι S.P S.F S.t := localRule

abbrev ops : Operations.{0} S.P S.F := Operations.ofFieldBasis S.P S.e

end Setup

structure Task where
  S : Setup
  z : S.Job

namespace Task

variable (a : Task)

abbrev N := a.z.val

abbrev act := EqualizerRAM.actual a.N.R a.S.v

abbrev plan := a.S.rule.execute a.S.ops a.S.e a.S.ht a.N a.z.property

def reply : Bits := Pullback.reply a.act a.plan.answer

def fee := a.S.rule.requests a.S.ops a.S.e a.S.ht a.z

def work := a.S.rule.work a.S.ops a.S.e a.S.ht a.z

def children : List Task :=
  (a.S.rule.children a.S.ops a.S.e a.S.ht a.z).map (Task.mk a.S)

def Good := a.N.degree ≤ a.S.s ∧ Pick.SimpleBound a.S.ℓ (a.N.A.outer a.N.η).range

theorem limit (h : a.Good) : a.fee ≤ localRequestBound a.S.s a.S.ℓ :=
  (effective_local_transport a.S.e a.N a.S.positive h.1 h.2).2.2

theorem exact_reply (h : a.Good) : a.reply =
    Pullback.reply a.act (a.N.localSolve a.S.e a.S.positive h.1 h.2).answer := rfl

end Task
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local

