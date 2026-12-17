import GITheory.FPT.Central
import GITheory.FPT.Section
import GITheory.Group.Height.Alignment.Choose
import GITheory.Group.Height.Proper.Classified
import GIMachine.Quartic.Affine.Height.Rates.Price

/-!
# Classification and price evaluation audit

The two public height estimates have a single classification premise.
The three conditional RAM constructions use no classification hypothesis.
-/

namespace GI.Verification.Catalog

#check CFSG.central_quotient
#check CFSG.central_quotient_iff
#check CFSG.section_height
#check CFSG.permutation_height
#check Height.Proper.classified_outer

example {K T : Type*} [Group K] [Group T] [IsSimpleGroup T]
    (hn : ¬ IsMulCommutative T) :
    (∃ p : K →* T, Function.Surjective p ∧ p.ker ≤ Subgroup.center K) ↔
      Nonempty ((K ⧸ Subgroup.center K) ≃* T) :=
  CFSG.central_quotient_iff hn

example : ∀ {G H : Type} [Group G] [Finite G] [Group H] [Finite H],
    CFSG → IsSection G H → Height.height H ≤ Height.height G :=
  @CFSG.section_height

example : ∀ {H X : Type} [Group H] [Finite H] [Finite X],
    CFSG → IsSection (Equiv.Perm X) H →
      Height.height H ≤ 2 ^ 564 * CFSG.Scale.cube * (Nat.log 2 (Nat.card X) + 1) :=
  @CFSG.permutation_height

example : CFSG.Factors → ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T],
    Height.mass (Simple.Outer T) ≤ 20282 * Height.mass T :=
  Height.Proper.classified_outer

example : CFSG → ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T],
    Height.mass (Simple.Outer T) ≤ 20282 * Height.mass T :=
  fun h => Height.Proper.classified_outer h.factors

#print axioms CFSG.central_quotient
#print axioms CFSG.central_quotient_iff
#print axioms CFSG.section_height
#print axioms CFSG.permutation_height
#print axioms Height.Proper.classified_outer

open GI.RAM.First.Quartic.Inflation.Affine.Height

#check Price.capped
#check Price.cutoff_test
#check Price.alternating

example {α : Type} {Γ : RAM.Formula.Context α} {n : α → ℕ} (hn : RAM.Formula.Num Γ n) :
    (RAM.Formula.Num Γ fun a => GI.Height.cap (n a)) ∧
    (RAM.Formula.Num Γ fun a => RAM.First.Image.bit (n a < GI.Height.cutoff)) ∧
    (RAM.Formula.Num Γ fun a => GI.Height.Alternating.price (n a)) ∧
    (RAM.Formula.Num Γ fun a => RAM.First.Image.bit (GI.Height.Alternating.TypeI (n a))) :=
  ⟨Price.capped hn, Price.cutoff_test hn, Price.alternating hn⟩

#print axioms Price.capped
#print axioms Price.cutoff_test
#print axioms Price.alternating

end GI.Verification.Catalog
