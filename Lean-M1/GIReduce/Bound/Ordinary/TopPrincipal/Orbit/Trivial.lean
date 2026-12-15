import GIReduce.Bound.Ordinary.TopPrincipal.Orbit.Cover
import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.Engine

/-!
# A single entry table for a completed scalar quotient

The identity reading on a singleton label records the whole vector.
A shared list of representatives gives the projective answer for
every target. One affine correction then recovers the vector.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Projected

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Tables GI.Vector.Affine.Frame.Coordinate

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : Frame.{0,0} p P d}

def singleton (N : Frame.{0,0} p P d) (hn : 0 < N.dimension) : Chart N where
  count := 1
  small := Nat.pow_pos hn
  labels := ⟨fun i _ => i,fun _ => rfl,fun _ _ _ => rfl⟩
  W _ := N.V
  read _ v := v
  transport _ g _ _ h := congrArg (N.action.act g) h
  separate _ _ h := congrArg N.action.annihilator (h 0)

theorem singleton_eq (hn : 0 < N.dimension) (x : N.VectorPair)
    (i j : Fin (singleton N hn).count) :
    (singleton N hn).entries x i j = x.solutions := by
  ext g
  change i = j ∧ N.action.act g x.source = x.target ↔ N.action.act g x.source = x.target
  exact and_iff_right (Subsingleton.elim (α := Fin 1) i j)

variable {cap : ℕ} {L : List N.G} (h : list N cap = some L)

include h in
theorem complete (x : N.VectorPair) :
    answers (raw x L) = N.projectiveSet x.source x.target := by
  rw [raw,Orbit.read_exact _ _ _ _ _ N.generated (cover h x.source).2]
  exact Set.ext (matches_iff _ _)

variable [DecidableEq P] (hs : N.action.Simple) (hn : 0 < N.dimension)

def cell (h : list N cap = some L) (x : N.VectorPair) (i j : Fin (singleton N hn).count) :
    Cell N ((singleton N hn).entries x i j) (allowance N cap) := by
  let a := compress N (raw x L)
  have ha : answers a.data = N.projectiveSet x.source x.target :=
    (compress_exact _).trans (complete h x)
  let z := N.restoreLine hs x.left a.data ha
  refine ⟨compress N z.answer,?_,readFee N cap + z.charge,?_⟩
  · rw [singleton_eq,compress_exact]
    exact z.exact
  exact Nat.add_le_add (Nat.le_add_left _ _) (N.restoreLine_le hs x.left a.data ha)

def engine (h : list N cap = some L) : Engine N (allowance N cap) where
  chart := singleton N hn
  setup := cap * (width N cap + width N cap * width N cap)
  limit := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  solve := cell hs hn h

end GI.Vector.Affine.Frame.Projected
