import Isomorphism.LogSquared.TablePlan
import Isomorphism.LogSquared.TableTransfer

/-!
# A packet-independent trace bound for the actual matcher

Each projected occurrence is realized by a single compact intersection.
For tables with at most d rows no large primitive action occurs.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Matching
open GI.Faithful GI.Tables GI.Bound GI.Vector.Homogeneous.Terminal
variable {G L : Type} [Group G] [Group L] {k s d n : ℕ}
    {R : Numbered k s G} {μ : G →* L} {r : Rates} {t : Tables.Input G}
    (H : Hint d R μ)


theorem play_calls (M : Enumeration.Match r d n R μ t) (f : Replies d) :
    ((play H M).requests f).length ≤
      (M.body.requests (Query.induced (send H) f)).length := by
  rw [play,Query.requests_substitute]
  exact (Query.flatMap_length_le _ _ 1 (fun _ _ => le_rfl)).trans (Nat.mul_one _).le

variable (main : CFSG) (hd : 5 ≤ d) (hk : d ≤ k)
    (hv : Visible μ t) (f : Replies d)

def Wide (t : Tables.Input G) (z : ℕ) : Prop :=
  Row.Enumeration.Broad (Row.Enumeration.service (Row.seed 0) hd main.factors.aut)
    R μ t hd H.bounded z

theorem solve_calls {z : ℕ} (hz : 1 ≤ z) (hw : Wide H main hd t z) :
    ((solve H main hd hk hv).requests f).length ≤ t.rows * (t.rows^3*z + 1) :=
  (play_calls H (engine H main 0 hd hk hv le_rfl) f).trans
    (Row.Enumeration.general_calls _ R μ t hd hk H.bounded hv le_rfl hz hw _)

theorem solve_small (ht : t.rows ≤ d) :
    ((solve H main hd hk hv).requests f).length ≤ t.rows * (t.rows^3 + 1) := by
  have h : Wide H main hd t 1 := Row.Enumeration.small_rows _ R μ t hd H.bounded ht
  simpa only [Nat.mul_one] using solve_calls H main hd hk hv f le_rfl h

end GI.LogSquared.Matching
end
