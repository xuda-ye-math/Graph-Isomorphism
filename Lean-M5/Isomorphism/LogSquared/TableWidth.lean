import GIReduce.Vector.Homogeneous.Enumeration.Orbits

/-!
# A count on the hierarchy independent of local computation

A pair with at most d children makes at most one request. Only
larger child actions need a separate estimate. The count is uniform
even for replies that do not represent the requested intersection.
-/

noncomputable section
set_option autoImplicit false
namespace GI.Vector.Homogeneous.Terminal.Row.Enumeration
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Quartic

variable {G L : Type} [Group G] [Group L] {d k s m n e b : ℕ}
    {μ : G →* L} {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    {r : Rates} (M : Service d r e b) (R : Numbered k s G) (t : Tables.Input G)
    (hd : 5 ≤ d) (hk : d ≤ k) (hg : GammaHat d L)

variable (p : Layer ρ σ) (hn : n ≤ t.rows) (hf : μ.ker ≤ ρ.toPerm.ker)
    (c : Cells G n) (a : Fin m) (hp : (p.children a).action.Primitive)
    (f : Replies R r t)

def WideBound (z : ℕ) : Prop :=
  ∀ {n m : ℕ} {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (q : Layer ρ σ) (h : n ≤ t.rows) (h₀ : μ.ker ≤ ρ.toPerm.ker)
    (c : Cells G n) (i : Fin m) (hp : (q.children i).action.Primitive) (u : G),
      SmallCells s c → d < (q.children i).points.length →
      ((dispatch M R t hd hk hg q h h₀ c i hp u).requests f).length ≤ z

theorem narrow_bound (ht : t.rows ≤ d) : WideBound (μ := μ) M R t hd hk hg f 1 := by
  intro n m ρ σ q h h₀ c i hp u hs hw
  exact False.elim (hw.not_ge ((q.count_le i).trans (h.trans ht)))

variable {z : ℕ} (hz : 1 ≤ z) (wide : WideBound (μ := μ) M R t hd hk hg f z)
    (hs : SmallCells s c)

include hz wide hs in
theorem pair_calls (j : Fin m) :
    ((pair M R t hd hk hg p hn hf c a hp j).requests f).length ≤ z := by
  rw [pair,Query.requests]
  split
  · exact Nat.zero_le _
  rename_i y _
  by_cases h : (p.children a).points.length ≤ d
  · rw [dispatch,dite_eq_left h,Layer.align]
    split
    · exact Nat.zero_le _
    exact hz
  exact wide p hn hf c a hp y.rep hs (lt_of_not_ge h)

include hz wide hs in
theorem tree_calls (T : Hierarchy ρ) (hk' : k ≤ d+s) :
    ((hierarchy M R t hd hk hg T hn hf c).requests f).length ≤ T.visits*z := by
  induction T with
  | single => exact Nat.zero_le _
  | layer p hp _ up ih =>
    let w := W r d e b (t.measure R)
    have he := matrix_within (fun i j => pair M R t hd hk hg p hn hf c i (hp i) j)
      f (b := ⟨w^20,z,w^13⟩) (by
        intro i j
        have h := pair_cost M R t hd hk hg p hn hf c i (hp i) f hk' hs j
        exact ⟨h.1,pair_calls M R t hd hk hg p hn hf c i (hp i) f hz wide hs j,h.2.2⟩)
    have hu := ih (p.parent_count.trans hn) (parent_fixed p hf) _
      (matrix_compact _ f fun i j => pair_compact M R t hd hk hg p hn hf c i (hp i) f j)
    rw [hierarchy,Query.requests_bind,List.length_append,Hierarchy.visits,Nat.add_mul]
    exact Nat.add_le_add he.2.1 hu

end GI.Vector.Homogeneous.Terminal.Row.Enumeration
end
