import Isomorphism.SingleExponential.Projection.ComponentEngine
import Isomorphism.SingleExponential.Auxiliary.Double.Physical
import Isomorphism.SingleExponential.Auxiliary.Layers.Branches
import Isomorphism.SingleExponential.Auxiliary.Refinement.Install
import Isomorphism.SingleExponential.Auxiliary.Layers.Faithful
import GITheory.Auxiliary.SingleExponential.Refinement.Alignment
import GIReduce.Auxiliary.SingleExponential.Refinement.Ground
import Lean.Util.CollectAxioms

/-!
# From displayed two-correction instructions to both graph interfaces

Fix the actual order of the faithful letters, the full forest charge,
the two-correction payload and the starting tree. No order bound on the
ambient group is supplied. The remaining hypotheses are listed explicitly.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Verification.SingleExponentialDouble

open GI.Auxiliary.SingleExponential.Recursion
open GI.RAM.Auxiliary.SingleExponential
open GI.RAM.Auxiliary.SingleExponential.Adaptive
open GI.SingleExponential

variable {P : Type 1} (a : Double.OrbitEntry P) {b c : ℕ}
    (f : a.Steps c)
    (preserve : (a.contract f).Preserves a.space)
    (bound : ∀ p, (a.payload p).length ≤ volume (a.pending p) (a.env p) ^ b)
    (restrict : Adaptive.Restrictor (a.encoding f))

include preserve bound restrict in
private theorem auxiliary : Physical (Double.reduction (a.solve f)) :=
  Double.Realizes.physical (a.realizes f preserve bound restrict)

include preserve bound restrict in
private theorem graph (h : CFSG) : UniformSingleExponentialGI :=
  of_physical_auxiliary h.factors _ (auxiliary a f preserve bound restrict)

/-- An ordinary comparison routine suffices. The delayed branches are internal. -/
private theorem scheduled (h : CFSG)
    (g : Components.Routine c) (hp : g.Preserves) (hr : g.Renders) :
    UniformSingleExponentialGI :=
  of_physical_auxiliary h.factors _ (g.physical hp hr)

private theorem programmed (h : CFSG) (s : Double.Site.Program c) (run : s.Renders) :
    UniformSingleExponentialGI :=
  of_physical_auxiliary h.factors _ (s.physical run)

private theorem projected (h : CFSG) (next : Double.Site.Continuation c)
    (run : next.Renders) : UniformSingleExponentialGI :=
  of_physical_auxiliary h.factors _ (next.physical run)

/-- A single balanced visit must still be implemented uniformly. This theorem
checks the concrete initial projection, history loop and installed replay. -/
private theorem history (h : CFSG) (v : Double.Site.Process c) (run : v.Renders) :
    UniformSingleExponentialGI :=
  of_physical_auxiliary h.factors _ (v.physical run)

/-- Read the original record, the first quotient and a single higher
layer. The loop, restart controller and all later graph calls are fixed. -/
private theorem layers (h : CFSG) (a : Double.Site.Prepared.Tests c) (run : a.Renders) :
    UniformSingleExponentialGI :=
  of_physical_auxiliary h.factors _ (a.physical run)

/-- Intermediate interface for a first and a higher comparison. -/
private theorem branches (h : CFSG) (S : SmallTable.Solver) (hc : 2 ≤ c)
    (a : Double.Site.Prepared.Residual c) (b : Double.Site.Prepared.CleanLayer c)
    (ha : a.Renders) (hb : b.Renders) : UniformSingleExponentialGI :=
  of_physical_auxiliary h.factors _ (Double.Site.Prepared.branches_physical S hc a b ha hb)

/-- Both initializations and all changes of side are internal. The
component engine and small-table service still have to be supplied. -/
private theorem engine (h : CFSG) (S : SmallTable.Solver) (hc : 2 ≤ c)
    (E : Double.Site.Prepared.Reduction.Engine c) (he : E.Renders) : UniformSingleExponentialGI :=
  of_physical_auxiliary h.factors _ (E.physical S hc he)

/-- No small-table oracle occurs in the remaining algorithmic input. -/
private theorem components (h : CFSG) (hc : 2 ≤ c)
    (E : Double.Site.Prepared.Reduction.Engine c) (he : E.Renders) : UniformSingleExponentialGI :=
  of_component_engine hc E h he

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  for name in [``auxiliary, ``graph, ``scheduled, ``programmed, ``projected, ``history, ``Components.Pending.run,
      ``components, ``of_component_engine, ``physical_components, ``fromComponents,
      ``SmallTable.solver, ``SmallTable.Problem.good, ``SmallTable.Problem.zero_good,
      ``SmallTable.Visible.physical, ``SmallTable.Visible.positive, ``SmallTable.Visible.zero,
      ``engine, ``Double.Site.Prepared.Reduction.Engine.physical,
      ``Double.Site.Prepared.Reduction.Engine.firstReport, ``Double.Site.Prepared.Reduction.Engine.higherReport,
      ``Double.Site.Prepared.AtRecord.evaluateSeed,
      ``Double.Site.Prepared.Reduction.AtArena.solve, ``Double.Site.Prepared.Reduction.AtArena.inspect,
      ``Double.Site.Prepared.Reduction.AtArena.compare, ``Double.Site.Prepared.Reduction.AtArena.interpret,
      ``Double.Site.Prepared.Reduction.Arena.rightSize, ``Double.Site.Prepared.Reduction.Arena.leftSize,
      ``HistoryRAM.Equation.fromResidue, ``HistoryRAM.RecordView.fromResidue,
      ``RefinementRAM.Current.rightRows, ``RefinementRAM.Current.leftRows, ``RefinementRAM.iterate,
      ``GI.Auxiliary.SingleExponential.Refinement.Driver.final,
      ``branches, ``Double.Site.Prepared.branches_physical, ``Double.Site.Prepared.branches_render,
      ``Double.Site.Prepared.Residual.report, ``Double.Site.Prepared.CleanLayer.report,
      ``GI.Auxiliary.Radical.Layer.Lifts.matrix_exact,
      ``GI.Auxiliary.Radical.Layer.Lifts.matrix_pass,
      ``GI.Auxiliary.SingleExponential.Linearization.Augmented.Action.Over.common,
      ``GI.Auxiliary.SingleExponential.Linearization.Augmented.Action.Over.invariant,
      ``GI.Auxiliary.SingleExponential.Linearization.Augmented.Action.Over.reader,
      ``GI.Auxiliary.SingleExponential.Refinement.first,
      ``GI.Auxiliary.SingleExponential.Refinement.higher,
      ``GI.Auxiliary.SingleExponential.Refinement.State.cutRight,
      ``GI.Auxiliary.SingleExponential.Refinement.State.cutLeft,
      ``GI.Auxiliary.SingleExponential.Refinement.State.right_drop,
      ``GI.Auxiliary.SingleExponential.Refinement.State.left_drop,
      ``Double.Site.Prepared.AtRecord.by_filter, ``Double.Site.Prepared.AtRecord.residueView,
      ``Double.Site.Prepared.residue_all, ``Double.Site.Prepared.first_small,
      ``Double.Site.Prepared.layer_all, ``Double.Site.Prepared.layer_keeps,
      ``Double.Site.Prepared.listed_left, ``Double.Site.Prepared.listed_right,
      ``HistoryRAM.RecordView.expose_bad, ``HistoryRAM.Equation.cutAt,
      ``GI.Auxiliary.SingleExponential.Layers.barrier, ``Components.Presented.universal,
      ``layers, ``Double.Site.Prepared.Tests.physical, ``Double.Site.Prepared.Tests.renders,
      ``Double.Site.Prepared.Tests.last, ``Double.Site.Prepared.Tests.dispatch,
      ``Double.Site.Prepared.Tests.read, ``Double.Site.Prepared.Report.exit,
      ``Double.Site.Prepared.Report.transfer, ``Double.Site.Prepared.Dispatch.full,
      ``Double.Site.Prepared.all_labels, ``HistoryRAM.Equation.final_claim,
      ``HistoryRAM.Equation.next_iff, ``HistoryRAM.Equation.required,
      ``Layers.counter, ``GI.Auxiliary.SingleExponential.Layers.complete,
      ``GI.Auxiliary.SingleExponential.Layers.Scan.frozen,
      ``Double.Site.Process.physical, ``Double.Site.Process.final_packet,
      ``Double.Site.Prepared.packet_size, ``Double.Site.Prepared.Visible.initial,
      ``Double.Site.Prepared.Dispatch.restart, ``Double.Site.Prepared.Dispatch.branch,
      ``Double.Site.Program.physical, ``Double.Site.Input.of_frame,
      ``Double.Site.Probe.allowed, ``Double.Site.Probe.bounded, ``Double.Site.Probe.Ready.handles,
      ``Double.Site.Question.Visible.ready, ``Double.Site.Visible.by_start,
      ``Double.Site.Continuation.physical, ``Double.Site.Prepared.iterate,
      ``Double.Site.Prepared.decided, ``Double.Site.Prepared.restarts,
      ``Double.Site.Prepared.final_instruction,
      ``Double.Site.Prepared.returns, ``Double.Site.Prepared.rejects, ``Double.Site.Prepared.projects,
      ``Components.entries_size, ``Components.Routine.restrictor,
      ``Components.Routine.preserves, ``Components.Routine.physical,
      ``Double.Job.data_size, ``Double.Realizes.physical,
      ``Double.OrbitEntry.realizes, ``Double.OrbitEntry.original, ``Double.OrbitEntry.initial_list,
      ``Double.OrbitEntry.child, ``Double.OrbitEntry.drop, ``Double.OrbitEntry.storage,
      ``Double.OrbitEntry.inspector, ``TreeWire.initial, ``TreeWire.size, ``DomainWire.size] do
    for ax in ← collectAxioms name do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {ax} in {name}"

#print axioms auxiliary
#print axioms graph
#print axioms scheduled
#print axioms projected
#print axioms history
#print axioms layers
#print axioms branches
#print axioms engine
#print axioms SmallTable.solver
#print axioms components

end GI.Verification.SingleExponentialDouble
