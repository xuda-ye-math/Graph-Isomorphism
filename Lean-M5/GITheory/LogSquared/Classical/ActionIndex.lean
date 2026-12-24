import GITheory.LogSquared.Classical.Chart
import GITheory.LogSquared.Classical.Index

/-!
# A polynomial index bound from an elementary subgroup

The action is needed only for the first dimension estimate. The
route records subsequent indices, including any terminal charge.
-/

namespace GI.LogSquared.Classical
open Multiplicative Module

theorem index_of_action {p q j c : ℕ} [Fact p.Prime] {U V K : Type*}
    [AddCommGroup U] [Module (ZMod p) U] [Fintype U]
    [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Multiplicative U →* (V ≃ₗ[K] V)) (hp : (p : K) ≠ 0)
    {g : U} {x : V} (hx : act ρ g x ≠ x)
    (ha : ∀ l f : Dual (ZMod p) U, l g = 1 → f g = 1 → Nonempty (Arrow ρ l f))
    (hc : Nat.card U = q^j) (hpq : p ≤ q) (hj : 2 ≤ j)
    (r : Route p q (j+1) (finrank K V) c) : c ≤ (finrank K V)^18 := by
  obtain ⟨l,_,hl,hd⟩ := rational_drop ρ hp hx ha
  rw [hc] at hd
  have pos : 0 < finrank K (cell ρ l) :=
    Nat.pos_of_ne_zero fun hz => hl (Submodule.finrank_eq_zero.mp hz)
  have hpr : Nat.Prime p := Fact.out
  exact r.polynomial hpr.pos (hpr.two_le.trans hpq) hpq hj pos hd

end GI.LogSquared.Classical
