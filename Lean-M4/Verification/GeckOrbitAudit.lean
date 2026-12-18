import GITheory.Group.Height.Outer.Geck.Positive.Diagram

/-!
# Independent checks for the D₄ and E₆ root orbits

Each hypothesis supplies a labeling of the simple roots by a standard
Cartan matrix. There is no order assumption on the diagram automorphism.
-/

namespace GI.Verify.GeckOrbit

open RootPairing GI.Geck GI.Geck.Bruhat

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} [Finite ι] [P.IsReduced]

theorem d4 (s : Fin 4 ≃ b.support)
    (hs : ∀ i j, b.cartanMatrix (s i) (s j) = CartanMatrix.D 4 i j)
    (D : Diagram b) (i : ι) (m n : ℕ) (hne : (D.root ^ m) i ≠ (D.root ^ n) i) :
    P.pairing ((D.root ^ m) i) ((D.root ^ n) i) = 0 ∧
      ∀ a c : ℤ, a ≠ 0 → c ≠ 0 → ∀ j : ι,
        P.root j ≠ a • P.root ((D.root ^ m) i) + c • P.root ((D.root ^ n) i) := by
  have h : TwistedType b 3 := Or.inl ⟨⟨s, hs⟩, rfl⟩
  have hp := orbit_pairing_pair h D i m n hne
  exact ⟨hp, orthogonal_not_mixed h.vertex.1 hp⟩

theorem e6 (s : Fin 6 ≃ b.support)
    (hs : ∀ i j, b.cartanMatrix (s i) (s j) = CartanMatrix.E 6 i j)
    (D : Diagram b) (i : ι) (m n : ℕ) (hne : (D.root ^ m) i ≠ (D.root ^ n) i) :
    P.pairing ((D.root ^ m) i) ((D.root ^ n) i) = 0 ∧
      ∀ a c : ℤ, a ≠ 0 → c ≠ 0 → ∀ j : ι,
        P.root j ≠ a • P.root ((D.root ^ m) i) + c • P.root ((D.root ^ n) i) := by
  have h : TwistedType b 2 := Or.inr ⟨⟨s, hs⟩, rfl⟩
  have hp := orbit_pairing_pair h D i m n hne
  exact ⟨hp, orthogonal_not_mixed h.vertex.1 hp⟩

theorem height_invariant (D : Diagram b) (i : ι) (t : ℕ) :
    b.height ((D.root ^ t) i) = b.height i := by
  rw [← diagramPower_root]
  exact diagram_height _ i

#print axioms d4
#print axioms e6
#print axioms height_invariant
#print axioms twisted_base_data
#print axioms diagram_even
#print axioms diagram_pairing_three
#print axioms orbit_pairing
#print axioms orbit_not_sum
#print axioms orbit_not_sub
#print axioms orbit_not_mixed

end GI.Verify.GeckOrbit
