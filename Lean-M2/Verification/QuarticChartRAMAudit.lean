import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.General.Run
import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Host.Installed
import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Flow.Source
import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Center.Exact
import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Ordinary.Exact
import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Ordinary.First
import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Callback.Dispatch
import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Matching.Run
import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Matching.Recover
import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Diagonal.Moving
import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Diagonal.Test
import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Align
import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Diagonal.Regions
import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Ports
import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Origins
import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Motion
import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Heavy.Ambient
import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Product
import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Denominator
import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Sources
import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Price

/-!
# Audit of the preliminary chart encoding

These tests cover common inputs and their costs for both chart ports.
-/

namespace GI.Verification.QuarticChartRAM

open GI.Quartic.Large.Linear.Jobs.ChartRAM GI.RAM.Formula

theorem available {α : Type} {Γ : Context α} (X : α → GI.Quartic.Large.Linear.Jobs.ChartRAM.Query) (tail : α → Bits)
    (h : Word Γ (fun a => (X a).word ++ tail a)) :
    Columns Γ X ∧ Word Γ (fun a => (X a).word) ∧ Word Γ tail := by
  obtain ⟨hd,hs⟩ := Data.read (X := X) (tail := tail) h
  exact ⟨hd.columns,hd.word,hs⟩

theorem price :
    ∃ A b : ℕ, ∀ (q : GI.Quartic.Large.Linear.Jobs.ChartRAM.Query) (s : ℕ), Fits q s → q.word.length ≤ A * (s+1)^b := by
  obtain ⟨A,b,h⟩ := Fits.packet_poly
  exact ⟨A,b,fun _ s hs => hs.length.trans (h s)⟩

#print axioms available
#print axioms Data.read
#print axioms Data.coset
#print axioms Data.columns
#print axioms price
#print axioms principal_word
#print axioms orbit_word
#print axioms principal_fits
#print axioms orbit_fits
#print axioms uniform_bound
#print axioms principal_source
#print axioms orbit_source
#print axioms Data.clip
#print axioms Data.denominator
#print axioms Data.selected
#print axioms Data.prepared
#print axioms Data.residual
#print axioms Heavy.Prepared.inner
#print axioms Heavy.Ready.ambient
#print axioms Heavy.PassData.stretch
#print axioms principal_nodup
#print axioms orbit_nodup
#print axioms Control.centers
#print axioms Control.action
#print axioms Control.width
#print axioms Control.rows
#print axioms Control.marks
#print axioms Control.matched
#print axioms principalSetting
#print axioms orbitSetting
#print axioms Given.control
#print axioms Replies.filter
#print axioms GI.RAM.Quartic.Focus.PairData.diagonal
#print axioms GI.RAM.Quartic.Focus.PairData.regions
#print axioms GI.RAM.Quartic.Focus.PairData.partAction

end GI.Verification.QuarticChartRAM
#print axioms GI.RAM.Quartic.Focus.PairData.control
#print axioms GI.RAM.Quartic.Focus.PairData.test
#print axioms GI.RAM.Quartic.Focus.Panels.data
#print axioms GI.Quartic.Large.Linear.Jobs.ChartRAM.Data.packed
#print axioms GI.Quartic.Large.Linear.Jobs.ChartRAM.Control.sameTop
#print axioms GI.Quartic.Large.Linear.Jobs.ChartRAM.Control.pair
#print axioms GI.Quartic.Large.Linear.Jobs.ChartRAM.Control.result
#print axioms GI.Quartic.Large.Linear.Jobs.ChartRAM.Matching.Known.run
#print axioms GI.Quartic.Large.Linear.Jobs.ChartRAM.Matching.Stage.exact
#print axioms GI.Quartic.Large.Linear.Jobs.ChartRAM.Matching.Stage.run
#print axioms GI.Quartic.Large.Linear.Jobs.ChartRAM.Callback.Known.run
#print axioms GI.Quartic.Large.Linear.Jobs.ChartRAM.Callback.exchange
#print axioms GI.Quartic.Large.Linear.Jobs.ChartRAM.Callback.Presentation.run
#print axioms GI.Quartic.Large.Linear.Jobs.ChartRAM.Callback.FrameJob.physical
#print axioms GI.Quartic.Large.Linear.Jobs.ChartRAM.Setting.slot_index
#print axioms GI.Quartic.Large.Linear.Jobs.ChartRAM.Given.relations
#print axioms GI.Quartic.Large.Linear.Jobs.ChartRAM.Given.ordinary
#print axioms GI.Quartic.Large.Linear.Jobs.ChartRAM.Site.ordinary
#print axioms GI.Quartic.Large.Linear.Jobs.ChartRAM.Site.matching
#print axioms GI.Quartic.Large.Linear.Jobs.ChartRAM.Twin.enter_eq
#print axioms GI.Quartic.Large.Linear.Jobs.ChartRAM.Twin.Input.presentation
#print axioms GI.Quartic.Large.Linear.Jobs.ChartRAM.Twin.Input.run
#print axioms GI.Quartic.Large.Linear.Jobs.ChartRAM.Twin.physical
#print axioms GI.Quartic.Large.Linear.Jobs.ChartRAM.Site.centers
#print axioms GI.Quartic.Large.Linear.Jobs.ChartRAM.Site.scheduled
#print axioms GI.Quartic.Large.Linear.Jobs.ChartRAM.Site.Schedule.visible
#print axioms GI.Quartic.Large.Linear.Jobs.ChartRAM.Running.run
#print axioms GI.Quartic.Large.Linear.Jobs.ChartRAM.plays
#print axioms GI.Quartic.Large.Linear.Jobs.ChartRAM.Host.orbit_display
#print axioms GI.Quartic.Large.Linear.Jobs.ChartRAM.Host.principal_display
#print axioms GI.Quartic.Model.Reduced.Installed.chart_of_tables
#print axioms GI.Quartic.Large.Linear.Jobs.ChartRAM.General.Stage.physical
#print axioms GI.Quartic.Large.Linear.Jobs.ChartRAM.General.Stage.run
