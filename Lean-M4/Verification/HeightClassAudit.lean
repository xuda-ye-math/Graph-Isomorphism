import GITheory.FPT.Classification
import GITheory.FPT.Scale
import GITheory.Group.Height.Section.Closure
import GITheory.Group.Height.Endpoints

/-!
# Independent checks of the height closure interface

The first group of checks uses no simple-group estimate. The final
checks quantify the two current inputs explicitly and apply the
bound to a quotient of an arbitrary subgroup of a permutation group.
-/

namespace GI.Verify.HeightClass

open GI.Height

example (G : Type) [Group G] [Finite G] (N : Subgroup G) [N.Normal] :
    height G ≤ height N + height (G ⧸ N) ∧
      height G ≤ 2^16 * Nat.log 2 (Nat.card G) :=
  ⟨height.extension N,(height.mass_bound G).trans (Nat.mul_le_mul_left _ (mass.le_log G))⟩

example (G : Type) [Group G] [Finite G] [Nontrivial G] :
    ∃ (F : Subgroup G) (_ : F.Normal), F.Characteristic ∧ F ≠ ⊥ ∧
      Witness (height G - 1) F ∧ height (G ⧸ F) < height G :=
  ⟨_,inferInstance,residual.last G⟩

example (I : Type) [Fintype I] (G : I → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (j : ℕ) : At j (∀ i, G i) ↔ ∀ i, height (G i) ≤ j := by
  rw [← height.le_iff,height.pi,Finset.sup_le_iff]
  simp

example (X : Type) [Fintype X] [DecidableEq X] (hv : 5 ≤ Nat.card X)
    (U : Subgroup (alternatingGroup X)) (hu : Nat.card X < U.index) :
    Nat.card X ^ 4 ≤ 2 ^ 40 * U.index ^ 3 :=
  GI.Height.Primitive.index_gap U hv hu

variable (models : GI.CFSG.Factors)
    (outer : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S] [Group.IsPerfect S],
      Group.IsSolvable (MulAut S ⧸ GI.Simple.inner S))

include models outer

example (X : Type) [Finite X] (D : Subgroup (Equiv.Perm X)) (B : Subgroup D) [B.Normal] :
    height (D ⧸ B) ≤ 2 ^ 564 * GI.CFSG.Scale.cube * (Nat.log 2 (Nat.card X) + 1) :=
  height.perm_section models outer
    ⟨D,QuotientGroup.mk' B,QuotientGroup.mk'_surjective _⟩

example (G H : Type) [Group G] [Group H] [Finite G] [Finite H] (f : G →* H) (j : ℕ) :
    (residual j G).map f ≤ residual j H :=
  Subgroup.map_le_iff_le_comap.mpr (residual.preserved models outer f j)

example (G H : Type) [Group G] [Group H] [Finite G] [Finite H]
    (D : Subgroup G) (f : D →* H) (hf : Function.Surjective f) :
    height H ≤ height G :=
  height.section models outer ⟨D,f,hf⟩

#print axioms GI.Height.height.simple
#print axioms GI.Height.residual.mem_succ
#print axioms GI.Height.residual.last
#print axioms GI.Height.height.pi
#print axioms GI.Height.classified_volume
#print axioms GI.Height.proper_nonalt
#print axioms GI.Height.primitive_alt
#print axioms GI.Height.residual.preserved
#print axioms GI.Height.height.section
#print axioms GI.Height.height.perm_section

end GI.Verify.HeightClass
