import GIReduce.Bound.Ordinary.TopPrincipal.Orbit.Answer

/-!
# Work of the truncated orbit traversal

Every round is charged for all expanded words and all pairwise
comparisons in pruning. The final oversized expansion is charged
even when the search fails. A completed orbit has at most the cap
many target comparisons and one scan per Schreier generator.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Projected

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Tables GI.Vector.Affine.Frame.Coordinate

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] {N : Frame.{0,0} p P d}

variable (N : Frame.{0,0} p P d) (v : N.V) (cap : ℕ)

def width := cap * (1 + 2*N.gens.length)

def rounds : ℕ → List N.G → ℕ
  | 0, _ => 0
  | k+1, L =>
    let A := Sift.expand N.gens L
    let T := Sift.prune (action N) (point N v) A
    A.length + A.length*A.length +
      if T.length ≤ L.length then 0
      else if T.length ≤ cap then rounds k T else 0

theorem rounds_le (k : ℕ) (L : List N.G) (h : L.length ≤ cap) :
    rounds N v cap k L ≤ k * (width N cap + width N cap * width N cap) := by
  induction k generalizing L with
  | zero => rw [rounds,zero_mul]
  | succ k ih =>
    have hx : (Sift.expand N.gens L).length ≤ width N cap := by
      rw [Sift.expand_length]
      exact Nat.mul_le_mul_right _ h
    rw [rounds,Nat.succ_mul,add_comm (k*_)]
    apply Nat.add_le_add (Nat.add_le_add hx (Nat.mul_le_mul hx hx))
    split
    · exact Nat.zero_le _
    split
    · exact ih _ ‹_›
    exact Nat.zero_le _

def readFee := cap + width N cap * (cap+1) + (Fintype.card P^2 + 1)

def fee := rounds N v cap cap [1] + readFee N cap

def allowance :=
  cap * (width N cap + width N cap * width N cap) + readFee N cap + (N.dimension+1)^30

theorem fee_le :
    fee N v cap + (N.dimension+1)^30 ≤ allowance N cap := by
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  cases cap with
  | zero => rw [rounds,zero_mul]
  | succ k => exact rounds_le _ _ _ _ _ (by simp)

end GI.Vector.Affine.Frame.Projected
