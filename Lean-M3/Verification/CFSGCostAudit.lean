import Isomorphism.Enumeration.OfCFSG
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
import GIModel.FPTOfQuartic
import GITheory.FPT.Estimates
import GITheory.FPT.Vector
import GITheory.FPT.Section
import GITheory.FPT.Primitive
import GIReduce.Bound.Height.Initial.Ordinary
import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Atoms
import Isomorphism.Quartic.Model.Graph
import Isomorphism.Quartic.Model.Reduced.Remaining
import Isomorphism.Quartic.Model.Reduced.Starts
import Isomorphism.Quartic.Model.Reduced.Independent
import Isomorphism.Quartic.Model.Reduced.Execution
import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Installed

/-!
# Check the dependency paths of the graph and cost theorems

The final application discharges every machine input of the intermediate
assembly. Check its full type and the project-local proof dependencies,
including definitions and private lemmas. The legacy classification predicate must not occur anywhere
on these paths. Every automorphism call uses an unrestricted degree or the
actual inner vector padding. Check the specializations at the named
classification separately from the deductions using only the internal
alternatives for simple factors.
-/

namespace GI.Verification.Catalog

#check CFSG.aut

example : ∀ {d : ℕ}, CFSG →
    Simple.ExceptionalAut.{0} d (max 17408 ((2 * CFSG.rootExponent) ^ 2)) :=
  @CFSG.aut

#check CFSG.vector_aut_clog_all

example : ∀ {s : Scales} {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T],
    CFSG → EmbedsSym s.d T → ¬ Simple.NaturalAlternating T →
      Nat.clog 2 (Nat.card (MulAut T)) ≤ 17408 * s.vectorPad.r ^ 2 :=
  @CFSG.vector_aut_clog_all

#check CFSG.Factors.aut

example : ∀ {d : ℕ}, CFSG.Factors →
    Simple.ExceptionalAut.{0} d (max 17408 ((2 * CFSG.rootExponent) ^ 2)) :=
  @CFSG.Factors.aut

#check CFSG.Factors.vector_aut_clog_all

example : ∀ {s : Scales} {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T],
    CFSG.Factors → EmbedsSym s.d T → ¬ Simple.NaturalAlternating T →
      Nat.clog 2 (Nat.card (MulAut T)) ≤ 17408 * s.vectorPad.r ^ 2 :=
  @CFSG.Factors.vector_aut_clog_all

#check Vector.Source.Atoms.adaptive_uncompressed_clog
#check CFSG.permutation_height
#check CFSG.Factors.permutation_height
#check GI.Quartic.Model.uniform

open GI.Faithful.Ordinary in
example {base : Frame.Raised.Plan} {k m : ℕ} {r : Tables.Rates}
    (main : CFSG.Factors) (A : GI.Quartic.Model.Active base k) (e : ℕ)
    (hm : 65 ≤ m) (X : GI.Quartic.Table.PreparedBlock 40 m r)
    (F : GI.Quartic.Large.FirstBlock m (GI.Quartic.Model.first main A e))
    (R : GI.Quartic.Large.SecondBlock m (GI.Quartic.Model.second main A e)) :
    UniformFPTGI :=
  (GI.Quartic.Model.uniform main A e hm X F R).fpt

section Components

open GI.Quartic
open GI.Quartic.Model.Reduced.Installed
open GI.RAM.First.Quartic.Inflation.Solvable (solver)

#check enumeration_of_components

example : ∀ (main : CFSG.Factors) (B : OrdinaryRAM.Components), Ready main solver B → UniformEnumerationGI :=
  enumeration_of_components

/-- Expand the remaining premise down to the individual visits, including the
fixed implementation of the upper arm and the degree-independent exit budget. -/
example (main : CFSG.Factors) (B : OrdinaryRAM.Components) :
    Ready main solver B ↔
      ∀ (d : ℕ) (hd : 5 ≤ d),
      ∀ (a : OrdinaryRAM.Invocation
        (OrdinaryRAM.install main (GI.Quartic.Model.Installed.sources base 0 main 0) d hd))
        (N : ℕ), a.credit ≤ N →
          B.At (Large.Linear.Engine.traversal solver) GI.Enumeration.Table.reserve
            (OrdinaryRAM.Invocation.exitPower (GI.Faithful.Ordinary.Frame.Enumeration.Model.plan base 0))
            a N :=
  Iff.rfl

#check enumeration_of_remaining
#check enumeration_of_live

example : ∀ (main : CFSG.Factors) (B : Routines), Remaining main B → UniformEnumerationGI :=
  enumeration_of_remaining

open GI.RAM GI.Faithful.Ordinary GI.Quartic.OrdinaryRAM in
/-- The layer routine is supplied by the proof. Expose every field that is
still required, with the installed controller and the same polynomial budget. -/
example (main : CFSG.Factors) (B : Routines) :
    Remaining main B ↔
      (∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (N : ℕ),
        a.credit ≤ N → ∀ y, a.visited y →
          (a.site y).VisibleComparisons GI.Enumeration.Table.reserve (controller main B) N) ∧
      (∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (N : ℕ),
        a.credit ≤ N → ∀ y, a.visited y →
          (a.site y).VisibleEquations GI.Enumeration.Table.reserve (controller main B) N) ∧
      (∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (N : ℕ),
        a.credit ≤ N → Large.Linear.Jobs.Visible.Cases a.I a.P a.f GI.Enumeration.Table.reserve B.extra a.reached
          (B.coefficient * N ^ B.exponent)) :=
  ⟨fun h => ⟨h.rows, h.active, h.extra⟩,
   fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

open GI.RAM GI.Faithful.Ordinary GI.Quartic.OrdinaryRAM in
example : ∀ (main : CFSG.Factors) (B : Routines),
    (∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (N : ℕ),
      a.credit ≤ N → ∀ y, a.visited y →
        (a.site y).VisibleComparisons GI.Enumeration.Table.reserve (controller main B) N) →
    (∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (N : ℕ),
      a.credit ≤ N → ∀ y, a.visited y →
        (a.site y).VisibleEquations GI.Enumeration.Table.reserve (controller main B) N) →
    (∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (N : ℕ),
      a.credit ≤ N → Large.Linear.Jobs.Visible.ActiveCases a GI.Enumeration.Table.reserve B.extra
        (B.coefficient * N ^ B.exponent)) →
    UniformEnumerationGI :=
  enumeration_of_live

#check enumeration_of_starts

example : ∀ (main : CFSG.Factors) (B : StartRoutines), StartsReady main B → UniformEnumerationGI :=
  enumeration_of_starts

open GI.RAM GI.Faithful.Ordinary GI.Quartic.OrdinaryRAM in
example (main : CFSG.Factors) (B : StartRoutines) :
    StartsReady main B ↔
      (∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (N : ℕ),
        a.credit ≤ N → ∀ y, a.visited y →
          Regular.Comparison.Starts (a.site y) B.first B.last GI.Enumeration.Table.reserve
            ((layerRoutine main).fee N) N) ∧
      (∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (N : ℕ),
        a.credit ≤ N → ∀ y, a.visited y →
          (a.site y).VisibleEquations GI.Enumeration.Table.reserve (startController main B) N) ∧
      (∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (N : ℕ),
        a.credit ≤ N → Large.Linear.Jobs.Visible.ActiveCases a GI.Enumeration.Table.reserve B.extra
          (B.coefficient * N ^ B.exponent)) :=
  ⟨fun h => ⟨h.starts, h.active, h.extra⟩,
   fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

end Components

open GI.Quartic GI.Quartic.Model.Reduced.Installed
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl

/-- This is the precise type *before* installing the RAM formulas.
The power index and its algorithm are visible quantifiers. -/
def executionType : Prop :=
  ∀ {k : ℕ} [GI.Enumeration.Cells k], GI.CFSG.Factors →
    TableRAM.Lifted.Computes → GI.RAM.First.Quartic.Inflation.Affine.Terminal.Renders →
    GI.UniformEnumerationGI

#check enumeration_of_execution
example : executionType := @enumeration_of_execution

def installType : Prop :=
  GI.CFSG.Factors → GI.RAM.First.Quartic.Inflation.Affine.Terminal.FixedVisible →
    GI.RAM.First.Quartic.Inflation.Affine.Terminal.LabelsVisible → GI.UniformEnumerationGI

example : installType := GI.Enumeration.of_chief_formulas

end GI.Verification.Catalog

open Lean

run_cmd do
  let env ← getEnv
  let libs := [`GIModel, `GITheory, `GIReduce, `GIMachine, `Isomorphism]
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let some (.thmInfo mainTheorem) := env.find? `GI.enumeration_of_cfsg |
    throwError "Missing final theorem"
  let .forallE _ hypothesis output .default := mainTheorem.type |
    throwError "Expected an explicit classification argument"
  unless mainTheorem.levelParams.isEmpty && hypothesis == mkConst `GI.CFSG &&
      output == mkConst `GI.UniformEnumerationGI do
    throwError "Unexpected enumeration signature"
  let specializations := [`GI.enumeration_of_cfsg, `GI.CFSG.aut, `GI.CFSG.vector_aut_clog_all,
    `GI.CFSG.primitive_alt, `GI.CFSG.proper_nonalt, `GI.CFSG.permutation_height]
  let targets := #[
    (`GI.enumeration_of_cfsg,
      [`GI.UniformEnumerationGI, `GI.Quartic.Model.Reduced.Installed.enumeration_of_execution,
       `GI.RAM.First.Quartic.Inflation.Affine.Terminal.fixed_visible,
       `GI.RAM.First.Quartic.Inflation.Affine.Terminal.labels_visible,
       `GI.Quartic.TableRAM.Lifted.computes, `GI.Enumeration.of_chief_formulas]),
    (`GI.CFSG.aut, [`GI.CFSG.Factors.aut]),
    (`GI.CFSG.vector_aut_clog_all, [`GI.CFSG.Factors.vector_aut_clog_all]),
    (`GI.CFSG.primitive_alt, [`GI.CFSG.Factors.primitive_alt]),
    (`GI.CFSG.proper_nonalt, [`GI.CFSG.Factors.proper_nonalt]),
    (`GI.CFSG.permutation_height, [`GI.CFSG.Factors.permutation_height]),
    (`GI.CFSG.Factors.aut, [`GI.CFSG.Factors.sizeCase, `GI.CFSG.rootExponent]),
    (`GI.Vector.Source.Atoms.adaptive_uncompressed_clog,
      [`GI.CFSG.Factors.vector_aut_clog_all, `GI.Scales.vectorPad_orders]),
    (`GI.CFSG.Factors.primitive_alt,
      [`GI.CFSG.Factors.outer_estimates, `GI.Height.primitive_alt_of_estimates]),
    (`GI.CFSG.Factors.proper_nonalt,
      [`GI.CFSG.Factors.outer_estimates, `GI.Height.proper_nonalt_of_estimates]),
    (`GI.CFSG.Factors.permutation_height, [`GI.CFSG.Factors.outer_estimates]),
    (`GI.Quartic.Model.uniform, []),
    (`GI.Quartic.Model.Reduced.Installed.enumeration_of_components,
      [`GI.Enumeration.Table.uniform_of_fixed, `GI.Enumeration.Exact.topProgram,
       `GI.RAM.First.Quartic.Inflation.Solvable.solver,
       `GI.RAM.QuarticProjection.Inflation.Affine.linear_priced,
       `GI.RAM.QuarticProjection.Inflation.Affine.principal_realized_enumeration,
       `GI.RAM.QuarticProjection.Inflation.Affine.nonlinear_realized_enumeration,
       `GI.Quartic.OrdinaryRAM.Components.At]),
    (`GI.Quartic.Model.Reduced.Installed.enumeration_of_remaining,
      [`GI.Quartic.Model.Reduced.Installed.enumeration_of_components,
       `GI.Quartic.Model.Reduced.Installed.ready_of_remaining,
       `GI.Quartic.Model.Reduced.Installed.layer_ready, `GI.Quartic.Model.Installed.layer]),
    (`GI.Quartic.Model.Reduced.Installed.enumeration_of_live,
      [`GI.Quartic.Model.Reduced.Installed.enumeration_of_remaining,
       `GI.Quartic.Model.Reduced.Installed.remaining_of_live,
       `GI.Quartic.Model.Reduced.Installed.gated_cases,
       `GI.Quartic.Model.Reduced.Installed.gate_price,
       `GI.Quartic.Model.Reduced.Installed.vectorPower_eq]),
    (`GI.Quartic.Model.Reduced.Installed.enumeration_of_starts,
      [`GI.Quartic.Model.Reduced.Installed.enumeration_of_live,
       `GI.Quartic.Model.Reduced.Installed.rows_of_starts,
       `GI.Quartic.Model.Reduced.Installed.rowPrograms,
       `GI.Quartic.OrdinaryRAM.Regular.Comparison.local_scripts,
       `GI.Quartic.Model.Installed.clipped]),
    (`GI.Quartic.Model.Reduced.Installed.enumeration_of_implementations,
      [`GI.Quartic.Model.Reduced.Installed.enumeration_of_starts,
       `GI.Quartic.Model.Reduced.Installed.implementations_iff,
       `GI.Quartic.Model.Reduced.Installed.ExecutesEquation,
       `GI.Quartic.OrdinaryRAM.Regular.Run]),
    (`GI.Enumeration.of_chief_formulas,
      [`GI.Quartic.Model.Reduced.Installed.enumeration_of_execution,
       `GI.Quartic.Model.Reduced.Installed.enumeration_of_implementations,
       `GI.Quartic.Model.Reduced.Installed.initializers,
       `GI.Quartic.Model.Reduced.Installed.attachment_of_tables,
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
       `GI.RAM.First.Quartic.Inflation.Affine.Terminal.Renders.relative,
       `GI.Vector.Affine.Frame.Chief.mixedCells,
       `GI.Vector.Affine.Frame.Chief.mixedPlan,
       `GI.Vector.Affine.Frame.Chief.orderedPlan,
       `GI.Vector.Affine.Frame.Chief.jointChart,
       `GI.Vector.Affine.Frame.Chief.jointRows,
       `GI.Vector.Affine.Frame.Chief.jointOrder,
       `GI.Vector.Affine.Frame.Chief.activeRows,
       `GI.Vector.Affine.Frame.Chief.AtomRow.entry,
       `GI.Quartic.Model.Reduced.Installed.vector_of_simple,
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
       `GI.Quartic.Model.Reduced.Installed.installed_matching,
       `GI.Quartic.TableRAM.Primitive.Abelian.enumerationTables,
       `GI.Quartic.TableRAM.Primitive.Abelian.enumerationAffine,
       `GI.Quartic.TableRAM.Primitive.Abelian.Traversal.enumerationRun,
       `GI.Quartic.TableRAM.Primitive.Labelled.Interpreter.enumerationDirect,
       `GI.Quartic.TableRAM.Primitive.Labelled.Clusters.point,
       `GI.Quartic.TableRAM.Primitive.Labelled.Clusters.fibre,
       `GI.Quartic.Model.Reduced.Installed.trace_price,
       `GI.Quartic.Model.Reduced.Installed.tracePrice_of_lengths,
       `GI.Quartic.Model.Reduced.Installed.auxiliary_price,
       `GI.Quartic.Model.Reduced.Installed.first_ready,
       `GI.Quartic.Model.Reduced.Installed.late_ready,
       `GI.Quartic.Model.Reduced.Installed.equations_of_execution,
       `GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External.top_of_render,
       `GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External.principal_of_render,
       `GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.refine,
       `GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External.top_from,
       `GI.Quartic.Model.Reduced.Installed.chart_of_tables,
       `GI.Quartic.Model.Reduced.Installed.auxiliary_of_scripts])]
  let forbidden := [`GI.Simple.OuterSolvable, `GI.Simple.ExplicitClassification, `GI.CFSG.aut_of_le,
    `GI.CFSG.remaining_of_le,
    `GI.CFSG.Factors.aut_of_le, `GI.CFSG.Factors.remaining_of_le]
  -- Compare generic reductions *after* validating their two leading binders.
  -- The power and the cells remain open here. Their closed instance enters
  -- at the installation theorem whose type is checked separately below.
  let stripCells : Expr → Elab.Command.CommandElabM Expr := fun ty => do
    let .forallE _ idx (.forallE _ cells body .instImplicit) .implicit := ty |
      throwError "Expected the explicit generic coordinate parameters"
    unless idx == mkConst `Nat && cells == mkApp (mkConst `GI.Enumeration.Cells) (.bvar 0) do
      throwError "Unexpected coordinate parameters"
    pure body
  let entry := `GI.Quartic.Model.Reduced.Installed.enumeration_of_components
  let some (.thmInfo t) := env.find? entry | throwError "Missing theorem {entry}"
  let .forallE _ premise (.forallE _ data (.forallE _ ready result .default) .default) .default :=
    (← stripCells t.type) | throwError "Expected exactly three explicit arguments for {entry}"
  -- The elaborator can eta-expand the solver over its three implicit arguments.
  -- Contract only that subterm before comparing the literal declaration names.
  let .app (.app (.app head main) solver) block := ready |
    throwError "Expected a three-argument readiness predicate for {entry}"
  let normalized := mkApp3 head main solver.eta block
  let expected := mkApp5 (mkConst `GI.Quartic.Model.Reduced.Installed.Ready) (.bvar 3) (.bvar 2)
    (.bvar 1) (mkConst `GI.RAM.First.Quartic.Inflation.Solvable.solver) (.bvar 0)
  unless t.levelParams.isEmpty && premise == mkConst `GI.CFSG.Factors &&
      data == mkConst `GI.Quartic.OrdinaryRAM.Components && normalized == expected &&
      result == mkConst `GI.UniformEnumerationGI do
    throwError "Unexpected type of {entry}"
  for (reduced, package, condition) in [
      (`GI.Quartic.Model.Reduced.Installed.enumeration_of_remaining,
       `GI.Quartic.Model.Reduced.Installed.Routines,
       `GI.Quartic.Model.Reduced.Installed.Remaining),
      (`GI.Quartic.Model.Reduced.Installed.enumeration_of_starts,
       `GI.Quartic.Model.Reduced.Installed.StartRoutines,
       `GI.Quartic.Model.Reduced.Installed.StartsReady)] do
    let some (.thmInfo u) := env.find? reduced | throwError "Missing theorem {reduced}"
    let .forallE _ premise (.forallE _ data (.forallE _ left result .default) .default) .default :=
      (← stripCells u.type) | throwError "Expected exactly three explicit arguments for {reduced}"
    let expected := mkApp4 (mkConst condition) (.bvar 3) (.bvar 2)
      (.bvar 1) (.bvar 0)
    unless u.levelParams.isEmpty && premise == mkConst `GI.CFSG.Factors &&
        data == mkConst package &&
        left == expected && result == mkConst `GI.UniformEnumerationGI do
      throwError "Unexpected type of {reduced}"
  let split := `GI.Quartic.Model.Reduced.Installed.enumeration_of_implementations
  let some (.thmInfo t) := env.find? split | throwError "Missing theorem {split}"
  let .forallE _ main (.forallE _ rows (.forallE _ active
      (.forallE _ extra out .default) .default) .default) .default := (← stripCells t.type) |
    throwError "Expected simple-factor estimates and three separate implementation proofs for {split}"
  unless t.levelParams.isEmpty && main == mkConst `GI.CFSG.Factors &&
      rows == mkApp3 (mkConst `GI.Quartic.Model.Reduced.Installed.InitializersExist) (.bvar 2) (.bvar 1) (.bvar 0) &&
      active == mkApp3 (mkConst `GI.Quartic.Model.Reduced.Installed.ActiveRoutineExists) (.bvar 3) (.bvar 2) (.bvar 1) &&
      extra == mkApp3 (mkConst `GI.Quartic.Model.Reduced.Installed.AuxiliaryBlocksExist) (.bvar 4) (.bvar 3) (.bvar 2) &&
      out == mkConst `GI.UniformEnumerationGI do
    throwError "Unexpected type of {split}"
  let combined := `GI.Quartic.Model.Reduced.Installed.enumeration_of_execution
  let some (.thmInfo t) := env.find? combined | throwError "Missing theorem {combined}"
  let some (.defnInfo expected) := env.find? `GI.Verification.Catalog.executionType |
    throwError "Missing execution signature"
  unless t.levelParams.isEmpty && t.type == expected.value do
    throwError "Unexpected input or result type in {combined}"
  let mut body ← stripCells t.type
  for _ in [:3] do
    let .forallE _ _ rest .default := body | throwError "Expected three explicit inputs in {combined}"
    body := rest
  unless body == mkConst `GI.UniformEnumerationGI do throwError "Extra input to {combined}"
  let some (.thmInfo installed) := env.find? `GI.Enumeration.of_chief_formulas |
    throwError "Missing chart installation"
  let some (.defnInfo spec) := env.find? `GI.Verification.Catalog.installType |
    throwError "Missing chart signature"
  unless installed.levelParams.isEmpty && installed.type == spec.value do
    throwError "Unexpected chart input"
  for (target, required) in targets do
    let some _ := env.find? target | throwError "Missing audit target {target}"
    for ax in ← collectAxioms target do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {target}"
    let mut pending := #[target]
    let mut seen : NameSet := {}
    let mut count : Nat := 0
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      if seen.contains n then continue
      seen := seen.insert n
      if forbidden.contains n then throwError "Unexpected dependency {n}"
      let some idx := env.getModuleIdxFor? n | continue
      let mod := env.header.moduleNames[idx.toNat]!
      unless libs.any (fun r => r.isPrefixOf mod) do continue
      let some info := env.find? n | throwError "Missing declaration {n}"
      count := count + 1
      for dep in info.getUsedConstantsAsSet do
        if !seen.contains dep then pending := pending.push dep
    if specializations.contains target then
      for dep in [`GI.CFSG, `GI.CFSG.factors] do
        unless seen.contains dep do throwError "Missing specialization {dep} in {target}"
    else if seen.contains `GI.CFSG then
      throwError "Unexpected dependence on the named classification in {target}"
    for dep in `GI.CFSG.Factors :: required do
      unless seen.contains dep do throwError "Missing dependency {dep} in {target}"
    logInfo m!"Checked {count} project-local dependencies of {target}."
