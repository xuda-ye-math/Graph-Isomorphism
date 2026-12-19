import GIReduce.Table.Label.Induced
import GIReduce.Table.Label.ActiveOrbit

/-!
# A transitive problem as an active restriction

With every point active the restriction data are forced by the kernel
condition. The standard mode then issues exactly the commands of the
transitive solver, in the same order and with the same charges.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.SmallTable

open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Label

variable {G H : Type} [Group G] [Group H] {s d n m u k : ℕ}
    {R : Numbered d s G} {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    {p : Layer ρ σ} (S : Scope R H) (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d)
    (τ : RightAction H (Fin k)) (i : Fin k) (hn : 1 ≤ n) (mode : Policy p u)
    (hk : ρ.toPerm.ker ≤ τ.toPerm.ker)

/-- The restriction with all points active. -/
def whole : Restriction τ i p Finset.univ d u where
  mode := .standard mode
  positive := Label.Orbit.active hn
  stable := (domain_univ ρ (Label.Orbit.kernel τ i ρ hk)).stable
  detect := (le_inf le_top le_rfl).trans (domain_univ ρ (Label.Orbit.kernel τ i ρ hk)).lower

theorem whole_solve (c : Cells H k) :
    (whole (d := d) τ i hn mode hk).solve S r t hd c =
      Label.Orbit.transitive S r t hd τ i hn mode hk c := rfl

/-- One row of the induced program is the restriction on its orbit roster. -/
theorem whole_one (c : Cells H k) :
    (whole (d := d) (Label.Orbit.roster S τ i).action (Label.Orbit.first S τ i) hn mode
        (hk.trans (Label.Orbit.kernel_roster τ _))).solve S r t hd (Label.Orbit.cells S τ c i) =
      Label.Orbit.one S r t hd τ hn mode hk c i := rfl

end GI.Auxiliary.SingleExponential.SmallTable
