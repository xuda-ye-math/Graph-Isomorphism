import Isomorphism.LogSquared.TableImage

/-!
# Long children of polynomial image order

The scan cutoff controls local work. The actual permutation order,
which can be much smaller, controls the number of recursive requests.
-/

noncomputable section
set_option autoImplicit false
namespace GI.Vector.Homogeneous.Terminal.Row.Enumeration
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Quartic

variable {G L : Type} [Group G] [Group L] {d k s m n e b : ℕ}
    {μ : G →* L} {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    {r : Rates} (M : Service d r e b) (R : Numbered k s G) (t : Tables.Input G)
    (hd : 5 ≤ d) (hk : d ≤ k) (hg : GammaHat d L)


theorem rows_cap (d : ℕ) : t.rows^11 ≤ cap d (t.measure R) := by
  have ht := t.header R
  exact (Nat.pow_le_pow_left (show t.rows ≤ t.measure R by omega) 11).trans
    (Nat.le_mul_of_pos_left _ (pow_pos (Scales.mk d).P_pos 11))

theorem image_bound (f : Replies R r t) {v : ℕ}
    (hi : SmallImages d t.rows v L) (hv : v ≤ cap d (t.measure R)) :
    WideBound (μ := μ) M R t hd hk hg f (v*t.rows + 1) := by
  intro n m ρ σ p hn hf c a hp u hs hw
  have ho := hi _ hp (visible_child p a hf) hw ((p.count_le a).trans hn)
  unfold dispatch
  split
  · omega
  split
  · rename_i l he
    have hl := (list_length _ _ he).trans ho
    exact (p.listed_within R a c u r t _ f l hs).2.1.trans
      ((Nat.mul_le_mul hl hn).trans (Nat.le_succ _))
  · rename_i he
    exact False.elim ((Image.overflow _ _ he).not_ge (ho.trans hv))

end GI.Vector.Homogeneous.Terminal.Row.Enumeration
end
