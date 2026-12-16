import GITheory.Vector.Affine.Constituents

/-!
# Detecting all the factors of a product action

A detector is a nonzero invariant space on which the action
descends to a product. The differences from each individual
factor span the entire space. Consequently no nonzero quotient
of it can have a trivial factor action.
-/

namespace GI.Vector.Source

open GI.FiniteAlgebra GI.Vector.Affine

variable {F G U I : Type} [Field F] [Group G] [AddCommGroup U] [Module F U]
    {T : I → Type} [∀ i, Group (T i)]

structure Detector (ρ : LinearRight F G U) (f : G →* ∀ i, T i) where
  A : Submodule F U
  nonzero : A ≠ ⊥
  stable : StableOn ρ ⊤ A
  kernel : ∀ g ∈ f.ker, ∀ v ∈ A, ρ.act g v = v
  active : ∀ i (B : Submodule F U),
    (∀ g, (∀ j, j ≠ i → f g j = 1) → ∀ v ∈ A, ρ.act g v - v ∈ B) → A ≤ B

end GI.Vector.Source
