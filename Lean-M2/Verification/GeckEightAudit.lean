import GITheory.Group.Height.Outer.Geck.Small.Eight

/-!
# Checks of the Weyl rank bound and diagram images

The chamber criterion gives equality of Weyl elements as soon as
their lists of simple root images agree. The two arithmetic tests
use triality over the eight-element field and the order-two twist
over the nine-element field. They test arbitrary subgroup quotients.
-/

namespace GI.Verification.GeckEightAudit

open RootPairing GI.Geck GI.Geck.Bruhat GI.Height.OuterBudget

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base} [Fintype ι] [P.IsReduced]

theorem weyl_simple_ext (w v : P.weylGroup)
    (h : ∀ i ∈ b.support, P.weylGroupToPerm w i = P.weylGroupToPerm v i) : w = v :=
  weyl_base_injective b (funext fun i => h i i.property)

theorem weyl_six (h : HasCartan b (CartanMatrix.E 6)) :
    Nat.card P.weylGroup ≤ 72^6 := by
  refine (weyl_order_rank b).trans ?_
  rw [h.rank]
  exact Nat.pow_le_pow_left (h.card Code.e6) _

variable {T : Type} [Group T]

theorem triality_eight [Finite T] (D : Diagram b) (h : HasCartan b (CartanMatrix.D 4))
    (U : Subgroup (D.standard 2 3 3)) (f : U →* T) (onto : Function.Surjective f) : Low T :=
  diagram_tiny_eight_low D (.inl ⟨h,rfl⟩) (by decide) (by decide) U f onto

theorem twisted_six_nine (D : Diagram b) (h : HasCartan b (CartanMatrix.E 6))
    (U : Subgroup (D.standard 3 2 2)) (f : U →* T) (onto : Function.Surjective f) :
    Nat.card T ≤ 2^1024 :=
  diagram_tiny_nine D (.inr ⟨h,rfl⟩) (by decide) (by decide) U f onto

#print axioms weyl_base_injective
#print axioms weyl_order_rank
#print axioms monomial_order_rank
#print axioms split_order_rank
#print axioms split_order_of_rank
#print axioms diagram_split_nine
#print axioms diagram_tiny_nine
#print axioms diagram_tiny_eight
#print axioms diagram_tiny_eight_low
#print axioms weyl_simple_ext
#print axioms weyl_six
#print axioms triality_eight
#print axioms twisted_six_nine

end GI.Verification.GeckEightAudit
