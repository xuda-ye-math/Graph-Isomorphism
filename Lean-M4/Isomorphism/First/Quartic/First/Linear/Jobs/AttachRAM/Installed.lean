import GIReduce.Bound.Enumeration.Ordinary.Cells
import Isomorphism.First.Enumeration.Table.Computes
import GIReduce.Bound.Enumeration.Ordinary.Actions
import GITheory.FPT.Classification
import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Display
import Isomorphism.First.Quartic.First.Linear.Jobs.Reach.Installed
import Isomorphism.Quartic.Model.Reduced.Active
import Isomorphism.Quartic.Model.Reduced.Scripts

/-!
# The installed attachment script

A projected table is followed, on success, by one synchronized chart.
The table implementation and traversal are shared by both segments.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Model.Reduced.Installed

open GI.RAM GI.Faithful.Ordinary GI.Quartic.OrdinaryRAM
open GI.Faithful.Ordinary.Frame.Enumeration.Model (enough)
open GI.RAM.First.Quartic.Inflation.Solvable (solver)
open GI.Quartic.Model.Installed (localPlan attachment_gate)
open GI.Quartic.Large.Linear GI.Quartic.Large.Linear.Jobs

variable (main : GI.CFSG.Factors)

theorem attachment_of_tables (table : TableRAM.EnumerationComputes (activeTables main) GI.Quartic.OrdinaryRAM.Timing.work) :
    ScriptFor main .attachment := by
  refine ⟨AttachRAM.Supports (activeTables main),
    AttachRAM.plays _ (Engine.traversal solver) table,?_⟩
  intro d hd a z hz _ tag
  exact AttachRAM.display (activeTables main) a (enough (localPlan base 0 0 d) 0) rfl
    (attachment_gate base 0 main 0 a) rfl HEq.rfl z hz tag

end GI.Quartic.Model.Reduced.Installed
