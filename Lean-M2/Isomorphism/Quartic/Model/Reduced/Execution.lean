import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Solver
import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Principal.Installed
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Installed
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Cells
import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Installed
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
Both consumers use the same ordered comparison grid. The label and
lifted table programs are installed here. The fixed-row reply is supplied
by the projection calculation at the final application.
-/

noncomputable section

namespace GI.Quartic.Model.Reduced.Installed

open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl

open GI.Faithful.Ordinary GI.RAM.First.Quartic.Inflation.Affine

variable (main : GI.CFSG.Factors)

theorem installed_matching : TableRAM.Computes (activeTables main) :=
  TableRAM.Primitive.Abelian.tables base.rates
    (a := Frame.Quartic.Model.exponent) (fun _ _ => main.aut)

theorem equations_of_execution (table : TableRAM.Computes (activeTables main))
    (render : Terminal.Renders) :
    ActiveRoutineExists main :=
  active_of_tables main table
    (External.top_of_render _ _ table ChiefScan.refine render _ _)
    (Principal.principal_program _ _ table _ _)

include main in
/-- Separate the fixed-row calculation from the two matching programs,
the auxiliary price and both initializers. The public theorem instantiates
this argument with the fixed-row implementation. -/
theorem fpt_of_execution
    (fixed : Terminal.FixedVisible) : UniformFPTGI :=
  let table := installed_matching main
  let render : Terminal.Renders := Terminal.render fixed Terminal.labels_visible
  fpt_of_implementations main (initializers main table)
    (equations_of_execution main table render)
    (auxiliary_of_scripts main (trace_price main) (vector_of_render main
      TableRAM.Lifted.computes (Terminal.Renders.relative render))
      (chart_of_tables main table) (attachment_of_tables main table))

end GI.Quartic.Model.Reduced.Installed
