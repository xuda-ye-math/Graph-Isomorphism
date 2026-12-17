import GITheory.Group.Height.Giant.Projection
import GITheory.Group.Height.Solvable

/-!
# Independent checks of the order-only height estimates

The last theorem is conditional on the explicit models and
Schreier solvability. The preceding
results use neither classification nor a bound on generating rank.
-/

namespace GI.Verify.Height

open GI.Height

example (G : Type) [Group G] [Finite G] [Group.IsSolvable G] :
    ∃ n, Subgroup.derivedSeries G n = ⊥ ∧ n^2 ≤ 256 * Nat.log 2 (Nat.card G) := by
  obtain ⟨n,hn,hb⟩ := GI.Height.solvable G
  exact ⟨n,hn,hb.trans (Nat.mul_le_mul_left _ (volume.le_log G))⟩

example (G : Type) [Group G] [Finite G] :
    ∃ N : Subgroup G, N.Normal ∧ Subgroup.centralizer (N : Set G) ≤ N ∧
      Nat.card G ≤ 2 ^ (10 * (Nat.log 2 (Nat.card N))^2) := by
  obtain ⟨N,h⟩ := Large.exists_large G
  have hv := h.size.trans (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left (volume.le_log N) 2))
  exact ⟨N,h.normal,h.centralizer_le,(volume.bounds G).2.trans
    (Nat.pow_le_pow_right (by decide) (by omega))⟩

example (m : ℕ) (hm : 5 ≤ m) :
    Alternating.raw m ≤ cap (Nat.log 2 (m.factorial / 2)) :=
  cap.alternating hm

example (t x a q e : ℕ) (ht : cutoff ≤ t) (h : t = x+a) (hx : 15*t ≤ 16*x)
    (ha : t ≤ 2^20*a^2) (hq : q*x.sqrt ≤ 4*a+x.sqrt)
    (hi : x < cutoff) (he : e^2 ≤ 256*x) :
    q + multiplier*cap x + e + 1 ≤ multiplier*cap t := by
  rw [add_assoc q]
  exact Giant.Steps.simple hq ht hx h ha (Or.inr ⟨hi,he⟩)

#print axioms GI.Height.Alternating.mass_eq
#print axioms GI.Height.volume.interval
#print axioms GI.Height.Large.exists_large
#print axioms GI.Height.solvable
#print axioms GI.Height.Derived.length
#print axioms GI.Height.Derived.square
#print axioms GI.Height.Alternating.price_gap
#print axioms GI.Height.Giant.alternative
#print axioms GI.Height.Giant.Chosen.peel
#print axioms GI.Height.Giant.projection

end GI.Verify.Height

