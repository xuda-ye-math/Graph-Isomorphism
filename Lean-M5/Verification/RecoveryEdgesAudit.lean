import GIMachine.Graph.Recovery.Assemble
import Isomorphism.LogSquared.Words

/-!
# Boundary and rejection tests for full replies

Compare an edgeless graph with the complete graph of the same order.
The graphs disagree on every pair of distinct vertices, yet both
generated groups must contain every permutation.
-/

set_option autoImplicit false

namespace GI.Verification.RecoveryEdges
open GI.Recovery

theorem empty {G H : SimpleGraph (Fin 0)} (a : Square G) (b : Square H)
    (z : Option (Equiv.Perm (Fin 0))) (hz : Correct G H z) :
    (Codec.fullReply 0).put (z,listing a,listing b) = [true,false,false,false] := by
  have left : listing a = [] := List.length_eq_zero_iff.mp (listing_length a)
  have right : listing b = [] := List.length_eq_zero_iff.mp (listing_length b)
  rw [left,right]
  cases z with
  | none => exact (hz ⟨isoOfCorrect (correct_empty G H)⟩).elim
  | some p => rw [Subsingleton.elim p (Equiv.refl _)]; rfl

theorem singleton (G : SimpleGraph (Fin 1)) (a : Square G) :
    listing a = [1] := by
  have hl : (listing a).length = 1 := listing_length a
  obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp hl
  rw [hp, Subsingleton.elim p 1]

theorem negative_pair {n : ℕ} (hn : 2 ≤ n) (z : FullReply n)
    (hz : FullCorrect ⊥ ⊤ z) :
    z.1 = none ∧ Subgroup.closure {p | p ∈ z.2.1} = ⊤ ∧
      Subgroup.closure {p | p ∈ z.2.2} = ⊤ := by
  refine ⟨?_,top_unique ?_,top_unique ?_⟩
  · have h := hz.1
    cases he : z.1 with
    | none => rfl
    | some p =>
      rw [he] at h
      let i : Fin n := ⟨0,by omega⟩
      let j : Fin n := ⟨1,hn⟩
      have ne : i ≠ j := by intro eq; exact Nat.zero_ne_one (congrArg Fin.val eq)
      exact ((SimpleGraph.bot_adj i j).mp
        ((h i j).mpr ((SimpleGraph.top_adj _ _).mpr (p.injective.ne ne)))).elim
  · intro p _
    apply (hz.2.1.2 p).mpr
    simp
  · intro p _
    apply (hz.2.2.2 p).mpr
    simp

theorem proper_rejected {n : ℕ} (hn : 2 ≤ n) (l : List (Equiv.Perm (Fin n)))
    (small : ∀ p ∈ l, p = 1) : Subgroup.closure {p | p ∈ l} ≠ ⊤ := by
  have le : Subgroup.closure {p | p ∈ l} ≤ ⊥ :=
    (Subgroup.closure_le _).mpr fun _ hp => Subgroup.mem_bot.mpr (small _ hp)
  intro eq
  rw [eq] at le
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,hn⟩
  have he : Equiv.swap i j = 1 := Subgroup.mem_bot.mp (le (Subgroup.mem_top _))
  have hij := Equiv.swap_apply_left i j
  rw [he] at hij
  exact Nat.zero_ne_one (congrArg Fin.val hij)

theorem missing_header {n : ℕ} (l : List (Equiv.Perm (Fin n))) :
    ¬ ∃ z, (Codec.fullReply n).decode (false :: (Codec.permutation n).list.put l) = some z := by
  rintro ⟨z,hz⟩
  have extra : (Codec.fullReply n).decode
      ((Codec.fullReply n).put z ++ [false]) = some (none,l,[]) := by
    rw [← (Codec.fullReply n).decode_iff.mp hz]
    exact (Codec.fullReply n).decode_put (none,l,[])
  have bad := (fullReply_no_suffix _ _ _ extra).2
  cases bad

#print axioms empty
#print axioms singleton
#print axioms negative_pair
#print axioms proper_rejected
#print axioms missing_header

end GI.Verification.RecoveryEdges
