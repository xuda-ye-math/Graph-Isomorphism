import GITheory.Group.Height.Outer.Geck.Small.Count
import GITheory.Group.Geck.Frobenius

/-!
# Small subquotients of the diagram groups

Triality uses at most 24 roots over a cubic extension. The order-two
twist uses at most 72 roots over a quadratic extension. Even the full
split groups fit below the small-order threshold for base fields with
at most four elements. A subgroup of the fixed points and any of its
homomorphic images inherit this bound.
-/

namespace GI.Geck.Bruhat

open RootPairing GI.Height.OuterBudget

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base} [Fintype ι] [P.IsReduced]
    {e p m : ℕ} [Fact p.Prime]

set_option exponentiation.threshold 1024 in
theorem diagram_split_tiny (h : TwistedType b e) (hm : 0 < m) (hq : p^m ≤ 4) :
    Nat.card (group b (GaloisField p (m*e))) ≤ 2^1024 := by
  obtain ⟨s⟩ := twisted_coloring h
  rcases h with ⟨h,rfl⟩ | ⟨h,rfl⟩
  · have hk : Nat.card (GaloisField p (m*3)) ≤ 4^3 := by
      rw [GaloisField.card p _ (Nat.mul_pos hm (by decide)).ne',pow_mul]
      exact Nat.pow_le_pow_left hq _
    exact (split_order_of_size s hk (h.card Code.d4) (by decide)).trans (by decide)
  · have hk : Nat.card (GaloisField p (m*2)) ≤ 4^2 := by
      rw [GaloisField.card p _ (Nat.mul_pos hm (by decide)).ne',pow_mul]
      exact Nat.pow_le_pow_left hq _
    exact (split_order_of_size s hk (h.card Code.e6) (by decide)).trans (by decide)

variable {T : Type*} [Group T]

theorem diagram_tiny_four (D : Diagram b) (h : TwistedType b e)
    (hm : 0 < m) (hq : p^m ≤ 4) (U : Subgroup (D.standard p m e))
    (q : U →* T) (onto : Function.Surjective q) : Nat.card T ≤ 2^1024 := by
  let _ := split_group_finite b (GaloisField p (m*e))
  exact (Nat.card_le_card_of_surjective _ onto).trans (U.card_le_card_group.trans
    ((D.standard p m e).card_le_card_group.trans (diagram_split_tiny h hm hq)))

theorem diagram_tiny (D : Diagram b) (h : TwistedType b e)
    (hm : 0 < m) (hq : p^m ≤ 3) (U : Subgroup (D.standard p m e))
    (q : U →* T) (onto : Function.Surjective q) : Nat.card T ≤ 2^1024 :=
  diagram_tiny_four D h hm (hq.trans (by decide)) U q onto

theorem diagram_tiny_low {S : Type} [Group S] [Finite S] (D : Diagram b)
    (h : TwistedType b e) (hm : 0 < m) (hq : p^m ≤ 4) (U : Subgroup (D.standard p m e))
    (q : U →* S) (onto : Function.Surjective q) : Low S :=
  Low.of_small (diagram_tiny_four D h hm hq U q onto)

end GI.Geck.Bruhat
