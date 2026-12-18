import GITheory.Group.Height.Outer.Geck.Small.Diagram

/-!
# Checks of the split and diagram order estimates

The split test uses the largest exceptional diagram and the full
small-field cutoff. The diagram tests select the cubic and quadratic
extensions separately and apply the result to arbitrary subgroup
quotients. The last check also counts their automorphisms.
-/

namespace GI.Verification.GeckTinyAudit

open RootPairing GI.Geck GI.Geck.Bruhat GI.Height.OuterBudget

private theorem binary_log_bound {u n : ℕ} (h : u ≤ 2^n) : Nat.log 2 u ≤ n := by
  have hb := Nat.log_mono_right (b := 2) h
  rwa [Nat.log_pow (by decide : 1 < 2)] at hb

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base} [Fintype ι] [P.IsReduced]

theorem split_eight {K : Type*} [Field K] [Finite K] {T : Type} [Group T] [Finite T]
    (h : HasCartan b (CartanMatrix.E 8)) (hk : Nat.card K ≤ 256)
    (q : group b K →* T) (onto : Function.Surjective q) : Low T := by
  obtain ⟨s⟩ := split_coloring (b := b) (.inr (.inr (.inr (.inr h))))
  exact split_small s (h.card Code.e8) (by rw [h.rank]) hk q onto

variable {T : Type*} [Group T] {p m e : ℕ} [Fact p.Prime]

theorem triality (D : Diagram b) (h : HasCartan b (CartanMatrix.D 4))
    (hm : 0 < m) (hq : p^m ≤ 3) (U : Subgroup (D.standard p m 3))
    (q : U →* T) (onto : Function.Surjective q) : Nat.card T ≤ 2^1024 :=
  diagram_tiny D (.inl ⟨h,rfl⟩) hm hq U q onto

theorem twisted_six (D : Diagram b) (h : HasCartan b (CartanMatrix.E 6))
    (hm : 0 < m) (hq : p^m ≤ 4) (U : Subgroup (D.standard p m 2))
    (q : U →* T) (onto : Function.Surjective q) : Nat.card T ≤ 2^1024 :=
  diagram_tiny_four D (.inr ⟨h,rfl⟩) hm hq U q onto

theorem automorphism_bound [Finite T] (D : Diagram b) (h : TwistedType b e)
    (hm : 0 < m) (hq : p^m ≤ 3) (U : Subgroup (D.standard p m e))
    (q : U →* T) (onto : Function.Surjective q) :
    Nat.log 2 (Nat.card (MulAut T)) ≤ 2^20 := by
  have he := binary_log_bound (GI.Simple.aut_square (diagram_tiny D h hm hq U q onto))
  exact he

#print axioms split_torus_order
#print axioms split_low_small
#print axioms split_small
#print axioms positive_card_twice
#print axioms split_order
#print axioms split_order_of_size
#print axioms diagram_split_tiny
#print axioms diagram_tiny_four
#print axioms diagram_tiny
#print axioms diagram_tiny_low
#print axioms split_eight
#print axioms triality
#print axioms twisted_six
#print axioms automorphism_bound

end GI.Verification.GeckTinyAudit
