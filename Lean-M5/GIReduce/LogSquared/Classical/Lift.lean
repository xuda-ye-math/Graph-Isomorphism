import GITheory.LogSquared.Classical.Reconstruct
import GIReduce.Algebra.Finite.Cost.Permutation.Derived

/-!
# Charging the commutator walk

The supplied list has one representative per input group element.
The dialogue counts products, inversions, comparisons and point moves.
The representation of a point or matrix and the cost of each of these
operations belong to the subsequent bit implementation.
-/

namespace GI.LogSquared.Classical.Words
open FiniteAlgebra.PermutationProgram

variable {G H : Type*} [Group G] [Group H] [Fintype G]

def walk (t : List (G × H)) : Plan (G × H) G (List (G × H)) :=
  (comms t t).bind (FiniteAlgebra.PermutationProgram.orbit 1)

def work (d a : ℕ) := a*(a*5) + orbitUnits d (a^2)

theorem work_le {n : ℕ} (hn : 0 < n) : work n n ≤ 17*n^5 := by
  have h (i : ℕ) (hi : i ≤ 5) : n^i ≤ n^5 := Nat.pow_le_pow_right hn hi
  unfold work orbitUnits orbitRound
  nlinarith [h 2 (by decide),h 3 (by decide),h 4 (by decide)]

variable [DecidableEq G] [DecidableEq H]

theorem walk_spec (r : G → H) (s : List G) :
    Computes firstAction (walk (s.map (tag r))) (values r s) (work (Fintype.card G) s.length) := by
  have he : NormalList.commutators (s.map (tag r)) (s.map (tag r)) = seeds r s := by
    simp [NormalList.commutators,seeds,List.flatMap_map,Function.comp_def]
  have hl : (s.map (tag r)).length ≤ s.length := (List.length_map ..).le
  apply ((comms_spec firstAction _ _ hl hl).replace he).bind
  exact orbit_spec firstAction 1 _ (seed_length r s).le

theorem walk_bound (r : G → H) (s : List G) (hs : s.length = Fintype.card G) :
    Computes firstAction (walk (s.map (tag r))) (values r s) (17 * (Fintype.card G)^5) := by
  apply (walk_spec r s).relax
  rw [hs]
  exact work_le Fintype.card_pos

end GI.LogSquared.Classical.Words
