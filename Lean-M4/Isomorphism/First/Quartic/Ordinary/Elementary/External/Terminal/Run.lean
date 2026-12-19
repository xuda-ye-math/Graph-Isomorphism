import GIReduce.Bound.Enumeration.Ordinary.Cells
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Bridge
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Cells
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Refine.Run

/-!
# Uniform external execution from label generators and one fixed-label solver
-/

noncomputable section

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open Layers

open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.Completion
open GI.Faithful.Ordinary.TopPrincipal
open scoped IsMulCommutative GI.Faithful.Layer.Slice


open GI.RAM.First.Quartic.Inflation.Affine.Terminal

open GI.Faithful.Ordinary.Frame

theorem top_of_fixed (t₀ : Raised.Plan) {ρ : Tables.Rates}
    (T : ∀ d, 5 ≤ d → Tables.Reduction ρ d) (good : TableRAM.EnumerationComputes T Timing.work)
    (labels : LabelsVisible) (fixed : FixedVisible) (layer : Routine) (m : ℕ) :
    Provides t₀ T layer m ExternalAt :=
  top_of_render t₀ T good Affine.ChiefScan.refine
    (fun z w => render fixed labels z
      ⟨w.degree,w.scale,w.data,w.survey,w.left,w.right,w.weight⟩) layer m


end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External
