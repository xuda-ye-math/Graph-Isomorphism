import GITheory.FPT.Height
import GITheory.FPT.Scale
import GITheory.Group.Height.Outer.Geck.Diagram.Final
import GITheory.Group.Height.Outer.Restricted
import GITheory.Group.Height.Section.Closure

/-!
# Diagram groups and the classification-only residual theorem

The matrix factorization is tested without a relation between the
orders of the diagram and the field automorphism. The height theorem
spells out the intermediate subgroup and its central quotient. The
last checks use a single explicit enumeration of the simple groups.
-/

namespace GI.Verify.GeckDiagramOuter

open RootPairing GI.Geck GI.Geck.Bruhat GI.Height.OuterBudget GI.Simple

section Twisted

variable {ι M N : Type} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} [Fintype ι] [P.IsReduced] (b : P.Base)
    (D : Diagram b) (K : Type) [Field K] [Finite K] (τ : RingAut K)
    {p m e : ℕ} [Fact p.Prime]

theorem chart (ht : TwistedType b e) :
    (⨆ O : Orb D, ⨆ _ : b.IsPos O.rep, fixedBlock D τ O) =
      (splitDatum b K).U ⊓ fixedGroup D τ := folded_U_eq ht D τ

theorem cell (ht : TwistedType b e) (g : Rep b K) (hg : g ∈ fixedGroup D τ) :
    ∃ u ∈ (foldedDatum D τ).U, ∃ n ∈ monomial b K ⊓ fixedGroup D τ,
      ∃ v ∈ (foldedDatum D τ).U, g = u*n*v :=
  (folded_fixed ht D τ).cells g hg

local instance {T : Type} [Group T] : (MulAut.conj (G := T)).range.Normal :=
  inner_normal T

theorem twisted_height {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    (ht : TwistedType b e) (hm : 0 < m) (J : Subgroup (D.standard p m e))
    (hJ : commutator (D.standard p m e) ≤ J) (q : J →* T)
    (hq : Function.Surjective q) (hk : q.ker ≤ Subgroup.center J)
    (U : Subgroup (MulAut T ⧸ (MulAut.conj (G := T)).range)) :
    GI.Height.height U ^ 2 ≤ 256 * max (2^64) (Nat.log 2 (Nat.card T)) := by
  rw [← GI.Height.volume.simple T]
  exact low_iff.mp (Low.of_diagram
    ⟨ι,M,N,inferInstance,inferInstance,inferInstance,P,inferInstance,b,D,p,
      inferInstance,m,e,hm,ht,J,hJ,q,hq,hk⟩) U

end Twisted

section Classification

variable (catalog : ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T],
      NaturalAlternating T ∨ ClassicalFamily T ∨ ExceptionalModel T)

include catalog

theorem section_height {T S : Type} [Group T] [Finite T] [IsSimpleGroup T]
    [Group.IsPerfect T] [Group S] [Finite S] (U : Subgroup (MulAut T ⧸ inner T))
    (q : U →* S) (hq : Function.Surjective q) :
    GI.Height.height S ^ 2 ≤ 256 * max (2^64) (Nat.log 2 (Nat.card T)) := by
  rw [← GI.Height.volume.simple T]
  exact (Estimates.of_classification catalog T).section ⟨U,q,hq⟩

end Classification

section SectionHeight

variable (catalog : GI.CFSG.Factors)

include catalog

theorem retained {A B : Type} [Group A] [Finite A] [Group B] [Finite B]
    (f : A →* B) (j : ℕ) :
    (GI.Height.residual j A).map f ≤ GI.Height.residual j B :=
  Subgroup.map_le_iff_le_comap.mpr
    (GI.Height.residual.preserved_of_estimates catalog catalog.outer_estimates f j)

theorem permutation {X : Type} [Finite X] (D : Subgroup (Equiv.Perm X))
    (B : Subgroup D) [B.Normal] :
    GI.Height.height (D ⧸ B) ≤ 2 ^ 564 * GI.CFSG.Scale.cube * (Nat.log 2 (Nat.card X) + 1) :=
  GI.Height.height.perm_section_of_estimates catalog catalog.outer_estimates
    ⟨D,QuotientGroup.mk' B,QuotientGroup.mk'_surjective _⟩

end SectionHeight

#print axioms Ordered.insert_read
#print axioms Ordered.unique
#print axioms Ordered.exists_product
#print axioms Ordered.unique_parts
#print axioms Ordered.fixed_parts
#print axioms chart
#print axioms fixed_monomial_unique
#print axioms folded_rep
#print axioms cell
#print axioms RootOrder.coordinates
#print axioms foldedUpperOrder
#print axioms foldedLowerOrder
#print axioms folded_squares
#print axioms folded_separated
#print axioms folded_faithful
#print axioms folded_large
#print axioms diagram_tiny_eight_low
#print axioms Low.of_diagram
#print axioms twisted_height
#print axioms Estimates.of_classification
#print axioms section_height
#print axioms retained
#print axioms permutation

end GI.Verify.GeckDiagramOuter
