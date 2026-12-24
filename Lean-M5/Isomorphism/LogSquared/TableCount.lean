import Isomorphism.LogSquared.TableWidth
import GIReduce.Vector.Homogeneous.Enumeration.Outer

/-!
# Counting requests through all row orbits

The decomposition may visit an orbit repeatedly. Charge it once for
each start row. One extra intersection suffices for each combination.
-/

noncomputable section
set_option autoImplicit false
namespace GI.Vector.Homogeneous.Terminal.Row.Enumeration
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Quartic

variable {G L : Type} [Group G] [Group L] {d k s m n e b : ℕ}
    {μ : G →* L} {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    {r : Rates} (M : Service d r e b) (R : Numbered k s G) (t : Tables.Input G)
    (hd : 5 ≤ d) (hk : d ≤ k) (hg : GammaHat d L)

    (hv : Visible μ t) (f : Replies R r t) (hsmall : k ≤ d+s)

include hsmall in
theorem program_calls {z : ℕ} (hz : 1 ≤ z) (wide : WideBound (μ := μ) M R t hd hk hg f z) :
    ((program M R t hd hk hg hv).requests f).length ≤ t.rows * (t.rows^3*z + 1) := by
  let w := W r d e b (t.measure R)
  have hcost : Orbit.Priced (orbitCalls M R t hd hk hg hv) f ⟨w^24,t.rows^3*z,w^13⟩ := by
    intro i
    have h := orbit_cost M R t hd hk hg hv f hsmall i
    refine ⟨h.1,?_,h.2.2⟩
    have hT := (t.hierarchy R i).visits_le.trans (Nat.pow_le_pow_left (Forest.orbit_le R t i) _)
    exact (tree_calls M R t hd hk hg (Forest.orbit_le R t i) (orbit_fixed R t hv i)
      _ f hz wide (Tree.compress_small R (t.orbit R i).cell) (t.hierarchy R i) hsmall).trans
      (Nat.mul_le_mul_right _ hT)
  exact (Orbit.within (by omega : 1 ≤ k) _ f hcost).2.1

end GI.Vector.Homogeneous.Terminal.Row.Enumeration
end
