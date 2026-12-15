import GITheory.Group.Height.Outer.Geck.Exponential.Conjugate

/-!
# Audit of leading weights and positive support

The inverse test takes just the lower bound on the original entries.
The support test uses words in an arbitrary set of matrices, and the
leading weight test expands the target Lie span and matrix projection.
-/

namespace GI.Verify.GeckLeading

open GI.Geck GI.Geck.Bruhat RootPairing
open scoped Classical

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base}
    {K : Type*} [Field K] [Fintype ι] {g : Rep b K}

theorem inverse {n : ℤ} (hn : 0 < n)
    (h : ∀ i j, (LinearMap.toMatrix' g.toLinearMap - 1) i j ≠ 0 →
      n ≤ height b (weight b i - weight b j)) :
    ∀ i j, (LinearMap.toMatrix' g.symm.toLinearMap - 1) i j ≠ 0 →
      n ≤ height b (weight b i - weight b j) :=
  inverse_height (g := g) hn h

theorem words {C : Set M} (hc : ∀ x ∈ C, ∀ y ∈ C, x+y ∈ C)
    (hp : ∀ x ∈ C, 0 < height b x) {S : Set (Rep b K)}
    (hs : ∀ x ∈ S, ∀ i j, (matrix x - 1) i j ≠ 0 → weight b i - weight b j ∈ C)
    (hg : g ∈ Subgroup.closure S) :
    ∀ i j, (matrix g - 1) i j ≠ 0 → weight b i - weight b j ∈ C := by
  have he : Subgroup.closure S ≤ positiveMatrix b K C hc hp :=
    (Subgroup.closure_le _).mpr fun x hx => hs x hx
  exact (mem_positiveMatrix hc hp).mp (he hg)

theorem leading [P.IsReduced] [CharZero K] {μ : M}
    (hg : g ∈ group b K) (hm : μ ≠ 0) (hc : μ ∈ rootCone b)
    (h : ∀ i j, (matrix g - 1) i j ≠ 0 → height b μ ≤ height b (weight b i - weight b j)) :
    (Matrix.of fun i j => if weight b i - weight b j = μ then (matrix g - 1) i j else 0)
      ∈ LieSubalgebra.lieSpan K (Mat b K)
        (Set.range (H (b := b) K) ∪ Set.range (E K) ∪ Set.range (F K)) :=
  leading_mem_of_height hg hm hc h

theorem transport {w : P.weylGroup} (hg : Moves w g)
    (μ : M) (A : Mat b K) (i j : Index b) (hij : weight b i - weight b j = w • μ) :
    (matrix g * A * matrix (g⁻¹)) i j =
      (matrix g * piece μ A * matrix (g⁻¹)) i j := by
  rw [← hg.piece_conj,piece_apply,ite_eq_left hij]

theorem shifts {w : P.weylGroup} (hg : Moves w g) {x : Rep b K} {C : Set M}
    (hx : ∀ i j, (matrix x - 1) i j ≠ 0 → weight b i - weight b j ∈ C)
    (i j : Index b) (h : (matrix (g*x*g⁻¹) - 1) i j ≠ 0) :
    ∃ μ ∈ C, w • μ = weight b i - weight b j :=
  Supported.conj hx hg i j h

#print axioms transport
#print axioms shifts
#print axioms inverse
#print axioms words
#print axioms leading
#print axioms GI.Geck.Bruhat.H_bracket_piece
#print axioms GI.Geck.Bruhat.piece_mul_zero_of_height

end GI.Verify.GeckLeading
