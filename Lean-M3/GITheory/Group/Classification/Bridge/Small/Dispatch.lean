import GITheory.Group.Classification.Bridge.Small.Orders

/-!
# Using the small alternatives in the explicit classification input

The indexed order proof is explicit because a bare isomorphism to a
named carrier supplies no arithmetic information by itself. The final
reduction lets the classical and exceptional proofs assume that the
catalog's elementary alternatives and every listed order are absent.
-/

namespace GI.Simple.SmallBridge

variable {ι : Type*} (H : ι → Type*) [∀ i, Group (H i)] {T : Type*} [Group T]

theorem indexed_card (hc : ∀ i, Nat.card (H i) ∈ orders)
    (h : ∃ i, Nonempty (T ≃* H i)) : Nat.card T ∈ orders := by
  obtain ⟨i,⟨e⟩⟩ := h
  rw [Nat.card_congr e.toEquiv]
  exact hc i

theorem indexed_small (hc : ∀ i, Nat.card (H i) ∈ orders)
    (h : ∃ i, Nonempty (T ≃* H i)) : Nat.card T ≤ 2^248 :=
  order_le (indexed_card H hc h)

end GI.Simple.SmallBridge

namespace GI.Simple

universe u

/-- Reduce the local target to the remaining cases. This lemma leaves
the exhaustive classification input for those cases as a premise. -/
theorem ExplicitClassification.of_remaining
    (h : ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T],
      (¬ ∃ p : ℕ, p.Prime ∧ Nonempty (T ≃* Multiplicative (ZMod p))) →
      (¬ ∃ n : ℕ, 5 ≤ n ∧ Nonempty (T ≃* alternatingGroup (Fin n))) →
      Nat.card T ∉ SmallBridge.orders → ClassicalFamily T ∨ ExceptionalModel T) :
    ExplicitClassification.{u} := by
  intro T _ _ _ _
  by_cases ha : ∃ n : ℕ, 5 ≤ n ∧ Nonempty (T ≃* alternatingGroup (Fin n))
  · exact SmallBridge.of_alternating ha
  right
  by_cases hs : Nat.card T ∈ SmallBridge.orders
  · exact Or.inr (Or.inl (SmallBridge.order_le hs))
  exact h T SmallBridge.no_cyclic ha hs

end GI.Simple
