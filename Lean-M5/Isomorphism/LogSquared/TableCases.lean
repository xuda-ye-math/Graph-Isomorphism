import Isomorphism.LogSquared.TableTrace
import Isomorphism.LogSquared.TableScan

/-!
# Two families with polynomial traces on arbitrarily many rows

Only the visible quotient is restricted. The faithful source and
the invisible kernel can have much larger order.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Matching
open GI.Faithful GI.Tables GI.Bound GI.Vector.Homogeneous.Terminal
variable {G L : Type} [Group G] [Group L] {k s d n : ℕ}
    {R : Numbered k s G} {μ : G →* L} {r : Rates} {t : Tables.Input G}
    (H : Hint d R μ)

open GI.Vector.Homogeneous.Terminal.Row.Enumeration

variable (main : CFSG) (hd : 5 ≤ d) (hk : d ≤ k)
    (hv : Visible μ t) (f : Replies d)

theorem solve_images {v : ℕ} (hi : SmallImages d t.rows v L)
    (h : v ≤ Row.Enumeration.cap d (t.measure R)) :
    ((solve H main hd hk hv).requests f).length ≤ t.rows * (t.rows^3*(v*t.rows+1)+1) := by
  have hw : Wide H main hd t (v*t.rows+1) := fun g =>
    image_bound _ _ t hd _ H.bounded g hi h
  exact solve_calls H main hd hk hv f (Nat.succ_pos _) hw

theorem solve_order (h : Nat.card L ≤ t.rows^11) :
    ((solve H main hd hk hv).requests f).length ≤ t.rows * (t.rows^3*(t.rows^12+1)+1) := by
  have hi : SmallImages d t.rows (t.rows^11) L :=
    Row.Enumeration.small_order H.bounded h
  simpa only [show t.rows^12 = t.rows^11*t.rows from pow_succ _ 11] using
    solve_images H main hd hk hv f hi (rows_cap R t d)

theorem solve_nilpotent [Group.IsNilpotent L] :
    ((solve H main hd hk hv).requests f).length ≤ t.rows * (t.rows^3+1) := by
  simpa only [Nat.zero_mul,Nat.zero_add,Nat.mul_one] using
    solve_images H main hd hk hv f (nilpotent H.bounded) (Nat.zero_le _)

end GI.LogSquared.Matching
end
