import GIReduce.Bound.Ordinary.TopPrincipal.Orbit.Cover

/-!
# Comparison count for the successful and failed quotient scans

The trace counts exactly the filter predicates evaluated by pruning
plus the expanded list lengths. Its first projection is the search
already used in the algorithm.
-/

namespace GI.Vector.Affine.Frame.Projected

open GI.Tables GI.Position.Batches

section Generic

variable {G X : Type*} [Group G] [DecidableEq X]
    (ρ : RightAction G X) (x : X) (s : List G) (cap : ℕ)

def comparisons : List G → ℕ
  | [] => 0
  | _ :: l => comparisons l + (Sift.prune ρ x l).length

theorem comparisons_le (l : List G) :
    comparisons ρ x l ≤ l.length*l.length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    rw [comparisons,List.length_cons,Nat.mul_succ]
    exact Nat.add_le_add (ih.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
      ((Sift.prune_sublist _ _ _).length_le.trans (Nat.le_succ _))

def trace : ℕ → List G → Option (List G) × ℕ
  | 0, _ => (none,0)
  | k+1, L =>
    let A := Sift.expand s L
    let T := Sift.prune ρ x A
    let z := if T.length ≤ L.length then (some L,0)
      else if T.length ≤ cap then trace k T else (none,0)
    (z.1,A.length + comparisons ρ x A + z.2)

theorem trace_exact (k : ℕ) (L : List G) :
    (trace ρ x s cap k L).1 = Bounded.search ρ x s cap k L := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    rw [trace,Bounded.search,Bounded.expandOnce]
    dsimp only
    split
    · rfl
    split
    · exact ih _
    rfl

theorem trace_le (k : ℕ) (L : List G) (h : L.length ≤ cap) :
    let w := cap * (1 + 2*s.length)
    (trace ρ x s cap k L).2 ≤ k * (w+w*w) := by
  induction k generalizing L with
  | zero => simp [trace]
  | succ k ih =>
    have he : (Sift.expand s L).length ≤ cap * (1 + 2*s.length) := by
      rw [Sift.expand_length]
      exact Nat.mul_le_mul_right _ h
    dsimp only
    rw [trace,Nat.succ_mul,add_comm (k*_)]
    apply Nat.add_le_add (Nat.add_le_add he ((comparisons_le _ _ _).trans
      (Nat.mul_le_mul he he)))
    split
    · exact Nat.zero_le _
    split
    · exact ih _ ‹_›
    exact Nat.zero_le _

end Generic

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d) (cap : ℕ)

theorem setup_trace :
    let := cosetEq N.Scalars (scalar N) (scalar_iff N)
    let t := trace (cosets N.Scalars) (QuotientGroup.mk 1) N.gens cap cap [1]
    t.1 = list N cap ∧ t.2 ≤ cap * (width N cap + width N cap * width N cap) := by
  let := cosetEq N.Scalars (scalar N) (scalar_iff N)
  refine ⟨trace_exact _ _ _ _ _ _,?_⟩
  cases cap with
  | zero => exact Nat.zero_le _
  | succ k => exact trace_le _ _ _ _ _ _ (by simp)

end GI.Vector.Affine.Frame.Projected
