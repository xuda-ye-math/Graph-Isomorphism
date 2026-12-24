import Isomorphism.LogSquared.ExplicitRun
import Isomorphism.LogSquared.WholeRate

/-!
# Explicit transport from two-pass descent

The same closure handles all tags, including empty tables. This price
counts matching and every internal subtree. Construction of the input
matrix from words and the bit implementation remain separate.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Explicit
open GI.Faithful GI.Vector.Homogeneous.Terminal
variable {v n d : ℕ} {c : Cover (Fin v)}

variable {a b u e f g k : ℕ} {params : Faithful.Parameters}
    (T : GI.Enumeration.Passes params d)
    (D : Direct (cutoff params.domains))
    (price : Pass.Priced T a b u e f g k) (ok : T.Correct)
variable (main : CFSG) (hd : 5 ≤ d) (hc : GammaHat d c.denote)
    (q : Request c)

def result : Reply c := (play main hd hc q).run (Whole.reply T hd D)

def charge := (play main hd hc q).totalCost (Whole.reply T hd D) (Whole.cost T hd D)

include ok in
theorem result_complete : Complete c q.solutions (result T D main hd hc q) :=
  play_correct main hd hc q _ fun j _ => Whole.correct T hd D ok j

include ok price in
theorem from_passes :
    Complete c q.solutions (result T D main hd hc q) ∧
    charge T D main hd hc q ≤ LogSquaredBudget
      (Matching.totalA Matching.rates (Whole.priceA params a f g D.fee))
      (Matching.totalB Matching.rates (Matching.packetPower 1)
        (13 * Whole.priceB params b u e g k)) (size d c q) d := by
  exact ⟨result_complete T D ok main hd hc q,
    play_total main hd hc q _ _ (Whole.reached T hd D price ok
      (by unfold size; omega) (by unfold size; omega))⟩

end GI.LogSquared.Explicit
end
