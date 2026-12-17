import GITheory.Group.Height.Outer.Geck.Triangular.Unique
import GITheory.Group.Height.Outer.Geck.Triangular.Root
import GITheory.Group.Height.Outer.Geck.Triangular.Unipotent

/-!
# Direct tests for the integral Geck matrices

The rational checks expand the generating matrices, the commutator
and the three triangular components. The last test works over an
arbitrary field of prime characteristic.
-/

namespace GI.Verify.GeckTriangular

open RootPairing GI.Geck GI.Geck.Bruhat
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base} [Fintype ι] [P.IsReduced]

theorem rational_mixed (i j : b.support) :
    let X := (GeckConstruction.e i).map (Int.castRingHom ℚ)
    let Y := (GeckConstruction.f j).map (Int.castRingHom ℚ)
    X * Y - Y * X =
      if i = j then (GeckConstruction.h i).map (Int.castRingHom ℚ) else 0 :=
  lie_E_F ℚ i j

theorem rational_split (A : Matrix (b.support ⊕ ι) (b.support ⊕ ι) ℚ) :
    let D := fun i : b.support => (GeckConstruction.h i).map (Int.castRingHom ℚ)
    let X := fun i : b.support => (GeckConstruction.e i).map (Int.castRingHom ℚ)
    let Y := fun i : b.support => (GeckConstruction.f i).map (Int.castRingHom ℚ)
    A ∈ LieSubalgebra.lieSpan ℚ _ (Set.range D ∪ Set.range X ∪ Set.range Y) ↔
      ∃! t : Mat b ℚ × Mat b ℚ × Mat b ℚ,
        t.1 ∈ Submodule.span ℚ (Set.range D) ∧
        t.2.1 ∈ Submodule.span ℚ {x | ∃ w i, nested X w i = x} ∧
        t.2.2 ∈ Submodule.span ℚ {x | ∃ w i, nested Y w i = x} ∧
        t.1 + t.2.1 + t.2.2 = A :=
  triangular_unique

theorem rational_degree (A : Mat b ℚ) (ha : A ∈ adjoint b ℚ) (μ : M)
    (hd : ∀ i j, A i j ≠ 0 → weight b i - weight b j = μ) (hn : A ≠ 0) (hm : μ ≠ 0) :
    (μ ∈ AddSubmonoid.closure (P.root '' b.support) ∨
      -μ ∈ AddSubmonoid.closure (P.root '' b.support)) ∧
    (∃ j, μ = P.root j) ∧
    ∀ B ∈ adjoint b ℚ, (∀ i j, B i j ≠ 0 → weight b i - weight b j = μ) →
      ∃ c : ℚ, B = c • A :=
  ⟨adjoint_sign ha hd hn,adjoint_root_of_ne ha hd hn hm,
    fun _ hb hd' => adjoint_line_of_ne ha hd hn hm hb hd'⟩

theorem simple_axis {K : Type*} [Field K] (A : Mat b K) (ha : A ∈ adjoint b K)
    (i : b.support) (n : ℕ) (hp : 0 < n) (hn : A ≠ 0)
    (hd : ∀ j k, A j k ≠ 0 → weight b j - weight b k = n • P.root i) :
    n = 1 ∧ ∃ c : K, c ≠ 0 ∧ A = c • (GeckConstruction.e i).map (Int.castRingHom K) := by
  obtain ⟨he,c,hc⟩ := adjoint_simple ha hd hn hp
  exact ⟨he,c,fun h => hn (by rw [hc,h,zero_smul]),hc⟩

omit [P.IsReduced] in
theorem upper_power {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (U : Subgroup ((Index b → K) ≃ₗ[K] (Index b → K)))
    (h : ∀ g ∈ U, ∀ i j, (LinearMap.toMatrix' g.toLinearMap - 1) i j ≠ 0 →
      height b (weight b j) < height b (weight b i)) :
    ∀ g : U, ∃ n : ℕ, g ^ p ^ n = 1 :=
  isPGroup_of_upper (U := U) (p := p) h

end GI.Verify.GeckTriangular

#print axioms GI.Verify.GeckTriangular.rational_mixed
#print axioms GI.Verify.GeckTriangular.rational_split
#print axioms GI.Verify.GeckTriangular.rational_degree
#print axioms GI.Verify.GeckTriangular.simple_axis
#print axioms GI.Verify.GeckTriangular.upper_power
#print axioms GI.Geck.Bruhat.lieSpan_le_of_stable
#print axioms GI.Geck.Bruhat.span_nested
#print axioms GI.Geck.Bruhat.mixed_bracket
#print axioms GI.Geck.Bruhat.triangular_span
#print axioms GI.Geck.Bruhat.lie_H_H
#print axioms GI.Geck.Bruhat.lie_H_E
#print axioms GI.Geck.Bruhat.lie_H_F
#print axioms GI.Geck.Bruhat.lie_E_F
#print axioms GI.Geck.Bruhat.triangular
#print axioms GI.Geck.Bruhat.triangular_zero
#print axioms GI.Geck.Bruhat.triangular_unique
#print axioms GI.Geck.Bruhat.adjoint_sign
#print axioms GI.Geck.Bruhat.adjoint_simple
#print axioms GI.Geck.Bruhat.adjoint_to_simple
#print axioms GI.Geck.Bruhat.adjoint_root_of_ne
#print axioms GI.Geck.Bruhat.adjoint_line
#print axioms GI.Geck.Bruhat.increasing_nilpotent
#print axioms GI.Geck.Bruhat.increasing_p_power
#print axioms GI.Geck.Bruhat.isPGroup_of_upper_map
#print axioms GI.Geck.Bruhat.isPGroup_of_upper
