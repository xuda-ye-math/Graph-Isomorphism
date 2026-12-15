import GIReduce.Bound.Ordinary.TopPrincipal.Orbit.Index

/-!
# Exact transport from a completed projective orbit

A single completed search provides a full source stabilizer by
Schreier generators. Compression takes place both before the scalar
equation and after lifting the exact solution.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Projected

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Tables GI.Vector.Affine.Frame.Coordinate

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : Frame.{0,0} p P d}

variable [DecidableEq P] (hs : N.action.Simple) (x : N.VectorPair)
    {L : List N.G} {cap : ℕ} (h : scan N x.source cap = some L)

def raw (x : N.VectorPair) (L : List N.G) :=
  Orbit.read (action N) (point N x.source) N.gens L (point N x.target)

omit [DecidableEq P] in
include h in
theorem raw_exact :
    answers (raw x L) = N.projectiveSet x.source x.target := by
  rw [raw,Orbit.read_exact _ _ _ _ _ N.generated (Bounded.representatives_valid h).2]
  exact Set.ext (matches_iff _ _)

omit [DecidableEq P] in
include h in
theorem raw_length {z : GeneratorCoset N.G} (hz : raw x L = some z) :
    z.generators.length ≤ cap * (2*N.gens.length) :=
  (Orbit.read_length _ _ _ _ _ hz).trans_le
    (Nat.mul_le_mul_right _ (Bounded.representatives_valid h).1)

def restored (h : scan N x.source cap = some L) : LinearAnswer N x.source x.target :=
  N.restoreLine hs x.left (compress N (raw x L)).data
    ((compress_exact _).trans (raw_exact x h))

include h in
theorem restored_bound : (restored hs x h).charge ≤ (N.dimension+1)^30 :=
  N.restoreLine_le hs x.left _ _

structure Reply (x : N.VectorPair) where
  result : N.Clipped
  exact : answers result.data = x.solutions
  work : ℕ
  limit : work ≤ (N.dimension+1)^30

def finish (h : scan N x.source cap = some L) : Reply x where
  result := compress N (restored hs x h).answer
  exact := (compress_exact _).trans (restored hs x h).exact
  work := (restored hs x h).charge
  limit := restored_bound hs x h

inductive Outcome (x : N.VectorPair) (cap : ℕ) where
  | solved (z : Reply x)
  | large (excess : cap < N.Scalars.index)

def attempt (cap : ℕ) : Outcome x cap :=
  match h : scan N x.source cap with
  | some _ => .solved (finish hs x h)
  | none => .large (overflow h)

end GI.Vector.Affine.Frame.Projected
