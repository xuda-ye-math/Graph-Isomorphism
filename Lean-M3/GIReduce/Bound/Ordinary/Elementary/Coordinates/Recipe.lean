import GIReduce.Bound.Ordinary.Elementary.Coordinates.Bounds

/-!
# Computing coordinate transitions column by column

Given preimages of the source basis, each column is obtained by
applying the original operator and the new projection. This suffices
to evaluate the transfer on arbitrary inputs, independently of any
choice in the abstract definition of the quotient action.
-/

noncomputable section

namespace GI.Vector.Coordinates.Family

open GI.FiniteAlgebra Module

variable {F U G I J : Type} [Field F] [AddCommGroup U] [Module F U] [Group G]
    {ρ : LinearRight F G U} (A : Family ρ) {i j : A.I} {g : G}
    (hg : A.labels.act i g = j)

theorem compute (s : A.W i → U) (hs : ∀ w, A.q i (s w) = w) (w : A.W i) :
    A.transfer g hg w = A.q j (ρ.act g (s w)) := by
  have e := A.transfer_eq hg (s w)
  rwa [hs] at e

variable (b : Basis I F (A.W i)) (u : I → U) (hu : ∀ t, A.q i (u t) = b t)

include hu in
theorem column (t : I) :
    A.transfer g hg (b t) = A.q j (ρ.act g (u t)) := by
  rw [← hu,A.transfer_eq]

variable [Fintype I]

def basisLift (w : A.W i) : U :=
  ∑ t, b.repr w t • u t

include hu in
theorem basisLift_eq (w : A.W i) : A.q i (A.basisLift b u w) = w := by
  simp only [basisLift,map_sum,map_smul,hu,b.sum_repr]

include hu in
theorem evaluate (w : A.W i) :
    A.transfer g hg w = ∑ t, b.repr w t • A.q j (ρ.act g (u t)) := by
  rw [A.compute hg (A.basisLift b u) (A.basisLift_eq b u hu)]
  simp only [basisLift,map_sum,map_smul]

include hu in
theorem coefficient (c : Basis J F (A.W j)) (w : A.W i) (k : J) :
    c.repr (A.transfer g hg w) k =
      ∑ t, b.repr w t * c.repr (A.q j (ρ.act g (u t))) k := by
  change c.coord k (A.transfer g hg w) = _
  rw [A.evaluate hg b u hu]
  simp only [map_sum,map_smul,smul_eq_mul,Basis.coord_apply]

include b in
theorem entries [Fintype J] [Module.Finite F U] (c : Basis J F (A.W j))
    {m : ℕ} (hu : finrank F U ≤ m^4) :
    Fintype.card (I × J) ≤ m^8 := by
  rw [Fintype.card_prod,← finrank_eq_card_basis b,← finrank_eq_card_basis c,
    show 8 = 4 + 4 from rfl,pow_add]
  exact Nat.mul_le_mul ((A.dimension i).trans hu) ((A.dimension j).trans hu)

end GI.Vector.Coordinates.Family
