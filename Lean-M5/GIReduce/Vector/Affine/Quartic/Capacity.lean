import GIReduce.Vector.Affine.Quartic.Restart
import GIReduce.Bound.Ordinary.TopPrincipal.Batch
import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Table

/-!
# Total number of local cells after restriction

Each pair of cosets contributes at most one nonzero vector question.
The index paid for those pairs is already a factor in the decrease
of normalized dimension. Consequently even the entire batch of leaves
fits the eighth power of the initial normalized dimension.
-/

namespace GI.Vector.Affine.Frame.Chief.Descent

open GI.Tables

variable {p d ℓ k : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (D : Descent N) (v w : N.V)
    (f : D.last.child.VectorPair → D.last.child.Raw)

theorem questions :
    ((D.last.batch v w).requests f).length ≤ D.last.embed.range.index ^ 2 := by
  rw [Restriction.batch,Collect.requests]
  have h := Query.flatMap_length_le D.last.pairs
    (fun i => (D.last.step v w i).requests f) 1
    (fun _ _ => D.last.child.onePair_count _ _ f)
  apply h.trans
  rw [Nat.mul_one,Restriction.pairs,List.length_product,List.length_finRange,
    ← Nat.pow_two,D.last.rows]

theorem cells (L : Coordinate.LocalTable D.last.child ℓ k) :
    ((D.last.batch v w).requests f).length * L.engine.calls ≤ N.action.weight ^ 8 := by
  have hi : D.last.embed.range.index ^ 2 ≤ D.last.embed.range.index ^ 8 := by
    have h := (Nat.pow_pos (by decide : 0 < 2) (n := D.restarts)).trans_le D.doubling
    exact Nat.pow_le_pow_right h (by decide)
  apply le_trans (Nat.mul_le_mul ((D.questions v w f).trans hi) L.calls)
  rw [← Nat.mul_pow]
  exact Nat.pow_le_pow_left D.last.weight _

end GI.Vector.Affine.Frame.Chief.Descent
