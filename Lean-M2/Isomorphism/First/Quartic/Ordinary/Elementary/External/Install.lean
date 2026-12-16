import Isomorphism.First.Quartic.Ordinary.Elementary.External.Promote

/-!
# The uniform external routine from a recorded terminal computation
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open Layers

open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Quartic
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

theorem top_from (t₀ : Raised.Plan) {ρ : Tables.Rates}
    (T : ∀ d, 5 ≤ d → Tables.Reduction ρ d) (good : TableRAM.Computes T)
    (compute : PrincipalComputation T) (layer : Routine) (m : ℕ) :
    Provides t₀ T layer m ExternalAt := by
  obtain ⟨r,run⟩ := @Cost.PlaysOn.compile.{_,0} (Replay T) (@Replay.sample ρ T)
    (Replay.plays good compute) m t₀ layer
  refine ⟨r,?_⟩
  intro d e k hd t U a y c N rate actual hc res bill x q h s hs
  subst layer
  let z := Installed.occurrence a y x q h s hs
  obtain ⟨u,hu⟩ := Installed.sample (T := T) a y x q h s hs rate actual
  have exec := @run u _ z.issued z.ask z.answer
  rw [hu] at exec
  exact exec rfl N (Nat.le_trans (by decide : 1 ≤ 2) res.cap.two) (z.paid res bill)

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External
