import GIReduce.Table.Fixed.Estimates.Search.Price

/-!
# Bounds for the intermediate lists in the charged atom search

Connect the abstract loop limits to the stabilizer, orbit, centralizer
and normal closure calculations. All bounds use the original degree b.
The generator length at a smaller degree may still be b².
-/

namespace GI.Tables.Fixed.AtomSearch

open GI.Service GI.Bound

variable {b m : ℕ} (hb : 1 ≤ b) {G X : Type} [Group G] [Fintype X] [DecidableEq X]
    (D : Domain G X) (s t : List G) (hs : s.length ≤ b^2) (ht : t.length ≤ b^2)
    (hx : Fintype.card X ≤ b)

include hb hs in
theorem expand_bound (l : List G) (hl : l.length ≤ m) :
    (Sift.expand s l).length + 1 ≤ m * letters b + 1 := by
  have hp : 1 ≤ b^2 := Nat.one_le_pow _ _ hb
  rw [Sift.expand_length]
  unfold letters
  exact Nat.add_le_add_right (Nat.mul_le_mul hl (by omega)) _

include hb hs hx in
theorem orbit_scan (x : X) (i : ℕ) :
    Fintype.card X * (Sift.expand s (Sift.stages D.ρ x s i)).length^2 ≤ traverse b b := by
  have hl : (Sift.stages D.ρ x s i).length ≤ b := by
    rw [← Sift.reached_card]
    exact (Finset.card_le_univ _).trans hx
  exact Nat.mul_le_mul hx (Nat.pow_le_pow_left (Nat.le_of_succ_le_succ
    (expand_bound hb s hs _ hl)) _)

include hb hs in
theorem element_scan [DecidableEq G] [Finite G] (i : ℕ)
    (hc : Nat.card (listGroup s) ≤ b^3) :
    b^3 * (Sift.expand s (elements s i)).length^2 ≤ traverse b (b^3) :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_succ_le_succ
    (expand_bound hb s hs _ ((elements_bound s i).trans hc))) _)

include hb ht hx in
theorem requests (x y : X) :
    (D.requests x t y).length ≤ b * letters b := by
  have hp : 1 ≤ b^2 := Nat.one_le_pow _ _ hb
  exact (D.request_length x t y).trans (Nat.mul_le_mul hx (by unfold letters; omega))

include hs ht in
theorem bracket : (NormalList.commutators s t).length ≤ SplitWork.working b := by
  rw [NormalList.commutators_length]
  have h := Nat.mul_le_mul hs ht
  unfold SplitWork.working
  rw [Nat.mul_assoc]
  omega

variable [DecidableEq G]

include hs hx in
theorem normal_pass (i : ℕ) :
    (NormalList.expand s (NormalList.stages D.ρ D.points s t i)).length ≤
      SplitWork.working b := by
  have h := NormalList.working_length_le D.ρ D.points s t D.faithful D.covers i
  rw [Nat.card_eq_fintype_card,← pow_two] at h
  have hn := Nat.pow_le_pow_left hx 2
  exact h.trans ((Nat.add_le_add hn (Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) hn)).trans
    (Nat.le_add_right _ _))

include hx in
theorem pair_scan (x y : X) (hg : listGroup s = ⊤) (hp : D.ρ.Primitive) :
    (D.pairReps s x y).length ≤ b^2 ∧ (D.centralList s x y).length ≤ b^5 :=
  ⟨(D.pairReps_length s x y).trans (Nat.pow_le_pow_left hx _),
   (D.centralList_length s x y hg hp).trans (Nat.pow_le_pow_left hx _)⟩

end GI.Tables.Fixed.AtomSearch
