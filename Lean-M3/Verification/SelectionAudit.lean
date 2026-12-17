import GIReduce.Position.Batches.Selection.Run

/-!
# Independent check of the generator algorithm for P1

Use an actual wreath subgroup and its regular permutation domain.
The local orders may vary by position. From generators of S, obtain
a short list for a solvable subgroup. Check both the stated solvable
quotient over the support kernel and the universal index guarantee.
-/

namespace GI.Verification.SelectionAudit

open Position Position.Batches WreathAction

universe v
variable {G X : Type v} [Group G] [Fintype X] [Fintype G] [DecidableEq X] [DecidableEq G]
  (S : Subgroup (Wreath G X)) [DecidableEq S]
  (xs : List X) (hx : ∀ x, x ∈ xs) (gs : List G) (hg : ∀ g, g ∈ gs)
  (s : List S) (hs : Subgroup.closure {g | g ∈ s} = ⊤)
  {t : ℕ} (ht : 0 < t) (hd : Fintype.card X ≤ 2^t)
  (A : X → Subgroup G) (hl : ∀ x, Nat.card (A x) ≤ 2^t)
  (ha : ∀ x, ∀ g : S, g.val.outer x = x → g.val.base x ∈ A x)

omit [DecidableEq X] [DecidableEq G] [Fintype X] [DecidableEq S] in
include hl ha in
theorem local_bound (x : X) : Nat.card (localMap S.subtype x).range ≤ 2^t := by
  have h : (localMap S.subtype x).range ≤ A x := by
    rintro _ ⟨g,rfl⟩
    exact ha x g.val g.property
  exact (Subgroup.card_le_of_le h).trans (hl x)

def answer : List S :=
  let R := Domain.regularDomain S.subtype_injective xs gs hx hg
  (R.select S.subtype_injective xs hx s hs ht hd (local_bound S A hl ha)).generators

theorem selection :
    let y := answer S xs hx gs hg s hs ht hd A hl ha
    let B := Subgroup.closure {g | g ∈ y}
    let K := (slots S.subtype).kernel t
    y.length ≤ (Fintype.card X * Fintype.card G)^2 ∧
      Group.IsSolvable B ∧ Group.IsSolvable ((K ⊔ B : Subgroup S) ⧸ K.subgroupOf (K ⊔ B)) ∧
      (K ⊔ B).index ≤ 2^(245 * Fintype.card X) ∧
      ∀ (N : Subgroup S) [_hn : N.Normal] (c : CompositionChain (S ⧸ N)), (N ⊔ B).index ≤ c.beta := by
  intro y B K
  let R := Domain.regularDomain S.subtype_injective xs gs hx hg
  let C := R.select S.subtype_injective xs hx s hs ht hd (local_bound S A hl ha)
  have hB : Group.IsSolvable B := C.solvable
  refine ⟨?_,hB,?_,C.index,?_⟩
  · apply C.small.trans
    rw [Nat.card_eq_fintype_card,Fintype.card_prod,pow_two]
  · rw [sup_comm K B]
    let e := QuotientGroup.quotientInfEquivProdNormalQuotient B K
    exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
  · intro N _ c
    exact R.all_quotients S.subtype_injective xs hx (local_bound S A hl ha) s hs N c

#print axioms Domain.select
#print axioms Domain.next_smaller
#print axioms Domain.all_quotients
#print axioms selection

end GI.Verification.SelectionAudit
