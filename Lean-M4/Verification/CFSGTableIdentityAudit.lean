import Isomorphism.Enumeration.OfCFSG
import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Split.Packet
import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Dispatch.Joined
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Cells
import Lean.Util.CollectAxioms
import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Clusters.Program
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Install
import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Host.Installed
import Lean.Util.FoldConsts
import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Program
import Isomorphism.Quartic.Model.Reduced.Scripts
import Isomorphism.Quartic.Model.Reduced.Execution
import Isomorphism.Quartic.Model.Reduced.Active
import Isomorphism.Quartic.Model.Reduced.Billing
import Isomorphism.First.Quartic.Ordinary.RowInitial.Installed
import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Port
import Isomorphism.First.Enumeration.Table.Installed
import Isomorphism.Quartic.Model.Reduced.Starts

/-!
# The table family used by the installed graph invocation

Both the rates and the reduction refer to the regular arm of the
installed solver. The two identifications are by reduction and need
neither a comparison of correct outputs nor a hypothesis on the ticket.
The pricing tests fix one common tariff before the degree is chosen.
-/

noncomputable section

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

namespace GI.Verification.Catalog.TablesAtSite

open GI.Faithful.Ordinary GI.Tables GI.Quartic.OrdinaryRAM
open GI.Quartic.Model.Reduced.Installed

variable (main : GI.CFSG.Factors)
    {d : ℕ} {hd : 5 ≤ d} (a : Invocation (installedAt main d hd))

example (y : Frame.Mixed.Ticket a.R _) :
    (a.site y).t.rates = Matching.rates base.rates Frame.Quartic.Model.exponent :=
  rfl

example (y : Frame.Mixed.Ticket a.R _) :
    HEq (a.site y).S.tables (Matching.tables base.rates hd main.aut) :=
  HEq.rfl

theorem table_of_residual
    (run : GI.Quartic.TableRAM.EnumerationResidualRuns
      (fun _ hd => Fixed.Prefix.service base.rates hd main.aut)) :
    GI.Quartic.TableRAM.EnumerationComputes (fun _ hd => Matching.tables base.rates hd main.aut) :=
  GI.Quartic.TableRAM.enumerationMatching base.rates (fun _ _ => main.aut) run

theorem table_of_branches
    (affine : GI.Quartic.TableRAM.Primitive.EnumerationAffineRuns base.rates Frame.Quartic.Model.exponent)
    (direct : GI.Quartic.TableRAM.Primitive.EnumerationDirectRuns base.rates Frame.Quartic.Model.exponent) :
    GI.Quartic.TableRAM.EnumerationComputes (fun _ hd => Matching.tables base.rates hd main.aut) :=
  GI.Quartic.TableRAM.Primitive.enumerationTables affine direct (fun _ _ => main.aut)

theorem first_of_branches
    (affine : GI.Quartic.TableRAM.Primitive.EnumerationAffineRuns base.rates Frame.Quartic.Model.exponent)
    (direct : GI.Quartic.TableRAM.Primitive.EnumerationDirectRuns base.rates Frame.Quartic.Model.exponent) :
    ∃ r, FirstReady main r :=
  first_ready main (table_of_branches main affine direct)

theorem rows_ready : ∃ r, FirstReady main r :=
  first_ready main (installed_matching main)

open Regular Regular.ElementaryControl

example (y : Frame.Mixed.Ticket a.R _) (layer : Routine) (N : ℕ)
    (hn : a.credit ≤ N) (hy : a.visited y) :
    Cost.Charge (a.site y) (billing base 0 0) layer N :=
  installed_charge main a y layer hn hy

open GI.RAM.Formula GI.Quartic.Large.Linear GI.Quartic.Large.Linear.Jobs
open GI.RAM.First.Quartic.Inflation.Affine

/-- Apply the final theorem with only the classification assumption. -/
theorem assembled_application (catalog : GI.CFSG) : GI.UniformEnumerationGI :=
  GI.enumeration_of_cfsg catalog

def applicationType : Prop :=
  ∀ (_ : GI.CFSG), GI.UniformEnumerationGI

/-- Check the ordered response computed at the site. An equality of
solution sets would give a different specification. -/
def expectedReply {cellPower : ℕ} [GI.Enumeration.Cells cellPower] : Prop :=
  ∀ {α : Type} {Γ : Context α} {d : α → ℕ} (z : ∀ i, Terminal.Point (d i)),
    Terminal.Shown Γ z → Terminal.Labels Γ z →
    ∀ i : ∀ b, (z b).Label, Num Γ (fun b => (i b).val) →
    Word Γ (fun b => GI.RAM.First.Quartic.Inflation.Solvable.reply
      ((z b).restricted (i b)) ((z b).fixed (i b)))

example : @Terminal.FixedVisible = @expectedReply := rfl

def expectedLabels {cellPower : ℕ} [GI.Enumeration.Cells cellPower] : Prop :=
  ∀ {α : Type} {Γ : Context α} {d : α → ℕ} (z : ∀ i, Terminal.Point (d i)),
    Terminal.Shown Γ z → Terminal.Labels Γ z

example : @Terminal.LabelsVisible = @expectedLabels := rfl

#check assembled_application
#print axioms assembled_application

open Lean

/- Check the exact inputs before following the proof and the bodies
of its private helpers. A dependency check on its own would miss an
unused additional hypothesis. -/
run_cmd do
  let target := `GI.Verification.Catalog.TablesAtSite.assembled_application
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for ax in ← collectAxioms target do
    unless allowed.contains ax do throwError "Unexpected axiom {ax} in {target}"
  let env ← getEnv
  let some (.thmInfo t) := env.find? target | throwError "Expected theorem {target}"
  let some (.defnInfo expected) := env.find? `GI.Verification.Catalog.TablesAtSite.applicationType |
    throwError "Missing expected application type"
  unless t.levelParams.isEmpty && t.type == expected.value do
    throwError "Unexpected input or result type in {target}"
  let some (.defnInfo actual) := env.find? `GI.RAM.First.Quartic.Inflation.Affine.Terminal.FixedVisible |
    throwError "Missing fixed-label obligation"
  let some (.defnInfo spec) := env.find? `GI.Verification.Catalog.TablesAtSite.expectedReply |
    throwError "Missing fixed-label specification"
  -- Separate elaborations generate different names for proofs of the prime instance.
  let left := `GI.RAM.First.Quartic.Inflation.Affine.Terminal.FixedVisible._proof_1
  let right := `GI.Verification.Catalog.TablesAtSite.expectedReply._proof_1
  let some (.thmInfo a) := env.find? left | throwError "Missing instance proof in the fixed-label definition"
  let some (.thmInfo b) := env.find? right | throwError "Missing instance proof in the specification"
  unless a.type == b.type do throwError "Different prime instance types"
  let renamed := spec.value.replace fun e =>
    if e.isConstOf right then some (mkConst left) else none
  unless actual.levelParams.isEmpty && actual.value == renamed do
    throwError "Unexpected fixed-label specification"
  let .forallE _ arg body .default := t.type | throwError "Expected one explicit input in {target}"
  unless arg == mkConst `GI.CFSG && body == mkConst `GI.UniformEnumerationGI do
    throwError "Unexpected input or conclusion of {target}"
  let some (.defnInfo labels) := env.find? `GI.RAM.First.Quartic.Inflation.Affine.Terminal.LabelsVisible |
    throwError "Missing action obligation"
  let some (.defnInfo labelSpec) := env.find? `GI.Verification.Catalog.TablesAtSite.expectedLabels |
    throwError "Missing label specification"
  unless labels.levelParams.isEmpty && labels.value == labelSpec.value do
    throwError "Unexpected label specification"
  let libs := [`GIModel, `GITheory, `GIReduce, `GIMachine, `Isomorphism]
  let blocked := [`GI.Simple.OuterSolvable, `GI.Simple.ExplicitClassification,
    `GI.CFSG.aut_of_le, `GI.CFSG.remaining_of_le,
    `GI.CFSG.Factors.aut_of_le, `GI.CFSG.Factors.remaining_of_le,
    `GI.Vector.Affine.Frame.Chief.quarticTable, `GI.Vector.Affine.Frame.Chief.relativeTable]
  let mut pending := #[target]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    if blocked.contains n then throwError "Unexpected dependency {n}"
    if let some idx := env.getModuleIdxFor? n then
      let mod := env.header.moduleNames[idx.toNat]!
      unless libs.any (fun r => r.isPrefixOf mod) do continue
    let some info := env.find? n | throwError "Unknown dependency {n} of {target}"
    count := count + 1
    for dep in info.getUsedConstantsAsSet do
      unless seen.contains dep do pending := pending.push dep
  for n in [`GI.CFSG, `GI.CFSG.factors, `GI.CFSG.Factors, `GI.UniformEnumerationGI, `GI.enumeration_of_cfsg,
      `GI.RAM.First.Quartic.Inflation.Affine.Terminal.fixed_visible,
      `GI.RAM.First.Quartic.Inflation.Affine.Terminal.labels_visible,
      `GI.RAM.First.Quartic.Inflation.Affine.Terminal.Shown.labels,
      `GI.RAM.First.Quartic.Inflation.Affine.Terminal.fixed_visible_of_branch,
      `GI.RAM.First.Quartic.Inflation.Affine.Terminal.Shown.fixedWord,
      `GI.RAM.First.Quartic.Inflation.Affine.Terminal.Shown.restoreVisible,
      `GI.RAM.First.Quartic.Inflation.Affine.Terminal.Shown.tails,
      `GI.RAM.First.Quartic.Inflation.Affine.Terminal.Shown.fromAmbient,
      `GI.RAM.First.Quartic.Inflation.Affine.Terminal.Point.indexed_eq,
      `GI.RAM.First.Quartic.Inflation.Affine.Terminal.Point.projected,
      `GI.RAM.First.Quartic.Inflation.Affine.Terminal.Point.agrees,
      `GI.RAM.First.Quartic.Inflation.Affine.Terminal.Parsed.lifts,
      `GI.RAM.First.Quartic.Inflation.Affine.Terminal.Parsed.indexed,
      `GI.RAM.First.Quartic.Inflation.Affine.Terminal.Parsed.routing,
      `GI.RAM.First.Quartic.Inflation.Affine.Terminal.Parsed.allRoutes,
      `GI.RAM.First.Quartic.Inflation.Affine.Terminal.Parsed.prices,
      `GI.RAM.First.Quartic.Inflation.Affine.Terminal.Parsed.withLifts,
      `GI.RAM.First.Quartic.Inflation.Affine.Terminal.branch_visible,
      `GI.Enumeration.of_chief_formulas,
      `GI.Quartic.Model.Reduced.Installed.enumeration_of_execution,
      `GI.Quartic.TableRAM.Lifted.computes,
      `GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame.Screen.Grid.installed,
      `GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame.Screen.Grid.ports,
      `GI.Quartic.TableRAM.Lifted.Large.pairs,
      `GI.Quartic.TableRAM.Lifted.Cover.Seen.chain,
      `GI.Quartic.TableRAM.Lifted.Cover.Seen.empty,
      `GI.Quartic.TableRAM.Lifted.Cover.Seen.strict,
      `GI.Quartic.TableRAM.Lifted.Cover.Traversal.run,
      `GI.Quartic.TableRAM.Lifted.Cover.FixedRow.bound,
      `GI.Quartic.TableRAM.Lifted.Cover.Point.area,
      `GI.Quartic.TableRAM.Lifted.Data.price,
      `GI.Quartic.TableRAM.Lifted.Live.portion,
      `GI.Quartic.TableRAM.Lifted.PrimitiveCase.output,
      `GI.Quartic.Model.Reduced.Installed.vector_of_render,
      `GI.Quartic.Model.Reduced.Installed.vector_of_linear,
      `GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame.Screen.Grid.computes,
      `GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame.Screen.linear_of_render,
      `GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame.Screen.Grid.seed,
      `GI.RAM.First.Quartic.Inflation.Affine.Terminal.Renders.atDirect,
       `GI.RAM.First.Quartic.Inflation.Affine.Terminal.RendersAt.relative,
      `GI.Vector.Affine.Frame.Chief.mixedCells,
      `GI.Vector.Affine.Frame.Chief.orderedPlan,
      `GI.Vector.Affine.Frame.Chief.mixedPlan,
      `GI.Vector.Affine.Frame.Chief.jointChart,
      `GI.Vector.Affine.Frame.Chief.jointRows,
      `GI.Vector.Affine.Frame.Chief.jointOrder,
      `GI.Vector.Affine.Frame.Chief.AtomRow.entry,
      `GI.Quartic.Model.Reduced.Installed.vector_of_simple,
      `GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame.Screen.execute,
      `GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame.Screen.overflow,
      `GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame.Screen.replay,
      `GI.Quartic.Large.Linear.Jobs.VectorRAM.Traversal.solve,
      `GI.Quartic.Large.Linear.Jobs.VectorRAM.Tape.tree,
      `GI.Quartic.Model.Reduced.Installed.vector_of_large_terminal,
      `GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.program,
      `GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.round,
      `GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.of_round,
      `GI.Quartic.Large.Linear.Jobs.VectorRAM.Radical.computes,
      `GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame.small_terminal,
      `GI.Quartic.Large.Linear.Jobs.VectorRAM.Split.division,
      `GI.Quartic.Model.Reduced.Installed.vector_order,
      `GI.RAM.First.Quartic.Inflation.Affine.Terminal.render,
      `GI.RAM.First.Quartic.Inflation.Affine.Terminal.entry,
      `GI.Quartic.Model.Reduced.Installed.enumeration_of_implementations,
      `GI.Quartic.Model.Reduced.Installed.initializers,
      `GI.Quartic.Model.Reduced.Installed.first_ready,
      `GI.Quartic.Model.Reduced.Installed.late_ready,
      `GI.Quartic.Model.Reduced.Installed.installed_charge,
      `GI.Quartic.OrdinaryRAM.billing_covers,
      `GI.Quartic.Model.Reduced.Installed.attachment_of_tables,
      `GI.Quartic.Model.Reduced.Installed.installed_matching,
       `GI.Quartic.TableRAM.Primitive.Abelian.enumerationTables,
       `GI.Quartic.TableRAM.Primitive.Abelian.enumerationAffine,
       `GI.Quartic.TableRAM.Primitive.Abelian.Traversal.enumerationRun,
      `GI.Quartic.TableRAM.Primitive.Labelled.Interpreter.enumerationDirect,
      `GI.Quartic.TableRAM.Primitive.Labelled.Clusters.point,
      `GI.Quartic.TableRAM.Primitive.Labelled.Clusters.fibre,
      `GI.Quartic.TableRAM.Primitive.Labelled.Clusters.leaf,
      `GI.Quartic.TableRAM.Primitive.Labelled.Stack.Effective.plays,
      `GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External.top_of_render,
      `GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External.principal_of_render,
      `GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.refine,
      `GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External.top_from,
      `GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External.Recorded.play,
      `GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal.principal_program,
      `GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect.orbit_program,
      `GI.Quartic.Model.Reduced.Installed.chart_of_tables,
      `GI.Quartic.Model.Reduced.Installed.trace_price,
      `GI.Quartic.Model.Reduced.Installed.tracePrice_of_lengths,
      `GI.Quartic.Large.Linear.Jobs.Visible.Limits.word_bound,
      `GI.Quartic.Large.Linear.Jobs.Visible.Limits.reply_bound,
      `GI.Quartic.Large.Linear.Jobs.ChartRAM.Host.principal_display,
      `GI.Quartic.Large.Linear.Jobs.ChartRAM.Host.orbit_display,
      `GI.Quartic.Model.Reduced.Installed.auxiliary_of_scripts,
      `GI.Quartic.Large.Linear.Jobs.Visible.compile] do
    unless seen.contains n do throwError "Missing dependency {n} of {target}"
  logInfo m!"Checked {count} project-local dependencies of {target}."

#print axioms active_of_tables
#print axioms tracePrice_of_lengths
#print axioms auxiliary_of_scripts

example {V C : ℕ → ℕ} (hv : Poly V) (hc : Poly C) :
    ∃ A b : ℕ, ∀ (h : GI.CFSG.Factors) (d : ℕ) (hd : 5 ≤ d)
      (a : Invocation (installedAt h d hd)) (N : ℕ), a.credit ≤ N →
      ∀ z : a.X.Job, a.reached z → (Jobs.packetAt z).word.length ≤ V N →
      (∀ v : a.X.Job, ((Jobs.packetAt v).output ((a.P.execute (.inr v)).run a.f)).length ≤ C N) →
      Jobs.Visible.Within a.P a.f z (a.auxStep z) (A * N^b) :=
  auxiliary_price hv hc

#print axioms rows_ready
#print axioms installed_charge
#print axioms auxiliary_price
#check first_ready
#print axioms first_of_branches
#check table_of_branches
#print axioms table_of_branches
#check table_of_residual
#print axioms table_of_residual

end GI.Verification.Catalog.TablesAtSite
