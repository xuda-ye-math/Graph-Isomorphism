import GIReduce.Bound.Ordinary.TopPrincipal.Orbit.Trivial

/-!
# Choosing a geometric engine only after overflow

A completed scalar quotient uses the singleton chart. Otherwise
charge the unsuccessful search to setup and use the supplied
engine, which receives a proof of the strict lower bound.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Projected

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Tables GI.Vector.Affine.Frame.Coordinate

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : Frame.{0,0} p P d}

variable {a b : ℕ}

def extend (E : Engine N b) (k : ℕ) (h : k+b ≤ a) : Engine N a where
  chart := E.chart
  setup := k+E.setup
  limit := (Nat.add_le_add_left E.limit _).trans h
  solve x i j :=
    let z := E.solve x i j
    ⟨z.reply,z.exact,z.work,z.bound.trans ((Nat.le_add_left _ _).trans h)⟩

variable [DecidableEq P] (hs : N.action.Simple) (hn : 0 < N.dimension)
    (cap : ℕ) (fallback : cap < N.Scalars.index → Engine N b)

def select : Engine N (allowance N cap + b) :=
  match h : list N cap with
  | some _ => extend (engine hs hn h) 0
      ((zero_add _).le.trans (Nat.le_add_right _ _))
  | none => extend (fallback (excess h))
      (cap * (width N cap + width N cap * width N cap))
      (Nat.add_le_add_right ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) _)

theorem selects_singleton (h : N.Scalars.index ≤ cap) :
    (select hs hn cap fallback).chart.count = 1 := by
  rw [select]
  split
  · rfl
  · exact False.elim ((excess ‹_›).not_ge h)

end GI.Vector.Affine.Frame.Projected
