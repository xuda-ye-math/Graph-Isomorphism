import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Auxiliary.Complete
import Isomorphism.First.Quartic.Ordinary.RowFocus.Pair
import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Auxiliary.Allowed
import Isomorphism.First.Quartic.Ordinary.RowFocus.Dispatch
import Isomorphism.First.Quartic.Ordinary.RowControl.Probe
import Isomorphism.First.Quartic.Ordinary.RowFocus.Stage
import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.Raised
import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Auxiliary.Roster
import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.Run
import Isomorphism.First.Quartic.Ordinary.RowFocus.Computes
import Isomorphism.First.Quartic.Ordinary.RowFocus.Send
import Isomorphism.First.Quartic.Ordinary.RowFocus.Recover
import Isomorphism.First.Quartic.Ordinary.Layers.Batch.Fill
import Isomorphism.First.Quartic.Ordinary.Layers.Batch.Gather
import Isomorphism.First.Quartic.Ordinary.RowRecover.Restore
import Isomorphism.First.Quartic.Ordinary.RowDialogue.Actual
import Isomorphism.First.Quartic.Ordinary.RowProgram.EarlyProbe
import Isomorphism.First.Quartic.Ordinary.RowProgram.EarlyPull
import Isomorphism.First.Quartic.Ordinary.RowProgram.LateProbe
import Isomorphism.First.Quartic.Ordinary.RowProgram.LatePull
import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Restore
import GIReduce.Bound.Ordinary.Nonprincipal.Realize.DirectTable

/-!
# Uniform row programs and the two local orbit costs

All eight programs are selected before the input row and the reply.
The matrix test, table input and kernel reconstruction use the displayed
row data. A full start routine also needs to produce those data.
Probe and recovery use an implementation of the installed table family.
The lifting formula has an explicit work-scale input. The direct table
has separate bounds for its local ledger and its scaled work.
-/

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

namespace GI.Verification.QuarticRowPorts

open GI.Quartic.OrdinaryRAM.Regular.Comparison

theorem ports (k : ℕ) :
    (∃ p, EarlyProbe Entry.firstEarly k p) ∧
    (∃ p, EarlyPull Entry.firstEarly k p) ∧
    (∃ p, EarlyProbe Entry.secondEarly k p) ∧
    (∃ p, EarlyPull Entry.secondEarly k p) ∧
    (∃ p, LateProbe Supported.firstLate k p) ∧
    (∃ p, LatePull Supported.firstLate k p) ∧
    (∃ p, LateProbe Supported.secondLate k p) ∧
    (∃ p, LatePull Supported.secondLate k p) :=
  ⟨early_first_probe k, early_first_pull k, early_second_probe k, early_second_pull k,
   late_first_probe k, late_first_pull k, late_second_probe k, late_second_pull k⟩

#print axioms GI.RAM.Quartic.Focus.Data.passes
#print axioms GI.RAM.Quartic.Focus.Data.packet
#print axioms GI.RAM.Quartic.Focus.Data.restore
#print axioms GI.Quartic.OrdinaryRAM.Regular.Layers.Plays.vector
#print axioms GI.Quartic.OrdinaryRAM.Regular.Layers.Plays.square
#print axioms GI.Quartic.OrdinaryRAM.Regular.Layers.Plays.fill
#print axioms GI.Quartic.OrdinaryRAM.Regular.Layers.Plays.gather
#print axioms GI.Quartic.OrdinaryRAM.Regular.RowFocus.TablesAt.ofComputes
#print axioms GI.Quartic.OrdinaryRAM.Regular.RowFocus.send
#print axioms GI.Quartic.OrdinaryRAM.Regular.RowFocus.recover
#check GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect.Fields.play_grid
#print axioms GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect.Fields.play_entry
#print axioms GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect.Fields.grid_cell
#print axioms GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect.Fields.play_grid
#print axioms GI.RAM.Quartic.Focus.Boundary.markedData
#print axioms GI.Quartic.OrdinaryRAM.Regular.RowFocus.stage
#print axioms GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect.Fields.play_raised
#print axioms GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect.Fields.chart_columns
#print axioms GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect.Fields.allowed
#check GI.Quartic.OrdinaryRAM.Regular.RowFocus.dispatchRaw
#print axioms GI.Quartic.OrdinaryRAM.Regular.RowFocus.dispatchRaw
#check GI.Quartic.OrdinaryRAM.Regular.RowFocus.dispatch
#print axioms GI.Quartic.OrdinaryRAM.Regular.RowFocus.dispatch
#print axioms GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect.Fields.play
#print axioms ports
#print axioms local_scripts
#print axioms GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect.Fields.entry
#print axioms GI.Faithful.Ordinary.OrbitSolver.direct_cost
#print axioms GI.Faithful.Ordinary.OrbitSolver.direct_price

end GI.Verification.QuarticRowPorts
