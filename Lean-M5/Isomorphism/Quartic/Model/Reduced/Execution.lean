import GIReduce.Bound.Enumeration.Ordinary.Cells
import Isomorphism.First.Enumeration.Table.Computes
import GIReduce.Bound.Enumeration.Ordinary.Model
import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Principal.Installed
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Cells
import Isomorphism.First.Enumeration.Table.Installed
import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Installed
import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Host.Installed
import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Clusters.Program
import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Port
import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Limits.Installed
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Refine.Run
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Bridge
import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Program
import Isomorphism.First.Quartic.Ordinary.RowLast.Installed
import Isomorphism.Quartic.Model.Reduced.Active
import Isomorphism.Quartic.Model.Reduced.Scripts

/-!
# Assembling the executions at the installed matching service

The affine traversal and direct labelled program run the same matching
service on its installed packets. This supplies both row initializers and
the chart and attachment scripts. The chief scan produces the last frame.
Both consumers use the same ordered comparison grid. The two physical
interfaces below specify the complete packet for a chief table and the
lifted table computation on the given cover.
-/

noncomputable section

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Model.Reduced.Installed

open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl

open GI.Faithful.Ordinary GI.RAM.First.Quartic.Inflation.Affine

variable (main : GI.CFSG.Factors)

theorem installed_matching : TableRAM.EnumerationComputes (activeTables main) :=
  TableRAM.Primitive.Abelian.enumerationTables base.rates
    (a := Frame.Enumeration.Model.exponent) (fun _ _ => main.aut)

theorem equations_of_execution (table : TableRAM.EnumerationComputes (activeTables main))
    (render : Terminal.Renders) :
    ActiveRoutineExists main :=
  active_of_tables main table
    (External.top_of_render _ _ table ChiefScan.refine render.atDirect _ _)
    (Principal.principal_program _ _ table _ _)

include main in
/-- Both interfaces concern concrete bit operations. All remaining
subroutines use the fixed RAM programs installed above. -/
theorem enumeration_of_execution
    (compute : TableRAM.Lifted.Computes) (render : Terminal.Renders) :
    UniformEnumerationGI :=
  let table := installed_matching main
  enumeration_of_implementations main (initializers main table)
    (equations_of_execution main table render)
    (auxiliary_of_scripts main (trace_price main) (vector_of_render main compute
      (Terminal.RendersAt.relative render.atDirect))
      (chart_of_tables main table) (attachment_of_tables main table))

end GI.Quartic.Model.Reduced.Installed
