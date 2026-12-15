import GIReduce.Abelian.Heavy.Central.Lists

/-!
# Independent checks of the center and centralizer generator routines

The membership criteria below use multiplication in the represented
group. Neither computation takes the quotient map or the subgroup as
an input.
-/

namespace GI.Verify.HeavyCentral

open GI GI.Service GI.Abelian.Heavy GI.Abelian.Heavy.Compute Subgroup Function

variable {G K X : Type} [Group G] [Group K] [Finite K] [Fintype X]
    [DecidableEq X] [DecidableEq G] (D : Domain G X)
    (s : List G) (hs : listGroup s = ⊤) (t : List G)

theorem sizes : (centerList D s hs t).length ≤ Fintype.card X ^ 2 ∧
    (centralizerList D s hs t).length ≤ Fintype.card X ^ 2 :=
  ⟨centerList_length D s hs t, centralizerList_length D s hs t⟩

variable {π : G →* K} {E : Subgroup K} [E.Normal] (onto : Surjective π)
    (kernel : listGroup t = π.ker) (accept : Accept E)

include onto kernel accept

theorem centralizer_membership (g : G) :
    g ∈ listGroup (centralizerList D s hs t) ↔ ∀ y ∈ E, y * π g = π g * y := by
  rw [centralizerList_correct D s hs t onto kernel accept, mem_comap, mem_centralizer_iff]
  rfl

theorem center_membership (g : G) :
    g ∈ listGroup (centerList D s hs t) ↔ π g ∈ E ∧ ∀ y ∈ E, y * π g = π g * y := by
  rw [centerList_correct D s hs t onto kernel accept, center_preimage,
    mem_inf, mem_comap, mem_comap, mem_centralizer_iff]
  rfl

theorem represented :
    (listGroup (centerList D s hs t)).map π = (center E).map E.subtype ∧
    (listGroup (centralizerList D s hs t)).map π = centralizer (E : Set K) := by
  rw [centerList_correct D s hs t onto kernel accept,
    centralizerList_correct D s hs t onto kernel accept,
    map_comap_eq_self_of_surjective onto, map_comap_eq_self_of_surjective onto]
  exact ⟨rfl, rfl⟩

theorem denominators :
    listGroup t ≤ listGroup (centerList D s hs t) ∧
    listGroup (centerList D s hs t) ≤ listGroup (centralizerList D s hs t) := by
  rw [centerList_correct D s hs t onto kernel accept,
    centralizerList_correct D s hs t onto kernel accept, kernel]
  exact ⟨π.ker_le_comap _, by rw [center_preimage]; exact inf_le_right⟩

#print axioms sizes
#print axioms centralizer_membership
#print axioms center_membership
#print axioms represented
#print axioms denominators
#print axioms centerList
#print axioms centralizerList
#print axioms centerList_correct
#print axioms centralizerList_correct
#print axioms Accept.simple_lift
#print axioms Accept.centralizer_preimage
#print axioms Central.Board.inner_iff
#print axioms Central.Board.marked_iff

end GI.Verify.HeavyCentral
