import GIMachine.Window.LogSquared.Projection

/-!
# Faithful descent with an explicit string, exact-frame and projection boundary

The tree accounts for charged visits. Only the direct leaf program has
a machine statement here. The other two algorithms require separate
implementations, correctness proofs and uniform trace bounds.
-/

set_option autoImplicit false

namespace GI.Verification.LogSquaredDescent
open GI.Faithful GI.LogSquared

theorem visits {p : Parameters} {d a b m : ℕ} {S : Expansion p d}
    (h : S.Priced a b m) (D : Direct (cutoff p.domains)) (hd : 1 < d)
    (x : Faithful.Input d) :
    ((S.driver D hd).solve x).tree.nodes ≤
      (x.degree+1)*(max 1 x.degree)^(4*(2*m)) := by
  have hn := Tree.nodes_le (h.tree D hd x).1
  rw [Driver.degree_eq,weight,zero_add] at hn
  exact hn

theorem equality {s v : ℕ} (hs : 1 < s) (h : v^4 = s^3) :
    route (Scales.mk 0).P s v = .recurse ∧ v < s := by
  have he := edge hs h.le
  refine ⟨he,?_⟩
  by_contra! hn
  have hp : s^3 < s^4 := Nat.pow_lt_pow_right hs (by decide)
  exact hp.not_ge ((Nat.pow_le_pow_left hn 4).trans h.le)

#print GI.Faithful.Window.HJ.Strings
#print GI.LogSquared.Exact.Priced
#print GI.LogSquared.Tight
#print GI.LogSquared.Project.Priced
#print GI.RAM.LogSquaredWindow.Live
#check GI.RAM.LogSquaredWindow.uniform
#print axioms GI.LogSquared.terminal_sharp
#print axioms GI.LogSquared.Candidate.rejected
#print axioms GI.LogSquared.combine
#print axioms GI.LogSquared.Exact.first_shape
#print axioms GI.LogSquared.Exact.initial
#print axioms GI.LogSquared.Project.sound
#print axioms GI.LogSquared.Project.price
#print axioms GI.LogSquared.Exact.whole_price
#print axioms GI.LogSquared.Pass.count
#print axioms GI.LogSquared.Pass.work
#print axioms GI.LogSquared.Expansion.Priced.cost
#print axioms GI.LogSquared.Exact.intersection
#print axioms GI.RAM.LogSquaredWindow.uniform
#print GI.LogSquared.Project.Large
#print GI.LogSquared.Project.Residual.remaining
#print axioms GI.LogSquared.Project.affordable_points
#print axioms GI.LogSquared.Project.good
#print axioms GI.LogSquared.Project.Residual.priced
#print axioms GI.RAM.LogSquaredWindow.projection
#print axioms visits
#print axioms equality

end GI.Verification.LogSquaredDescent
