import Lean.CoreM
import Lean.Replay
import Lean.Util.Sorry
import Lean.Util.FoldConsts
import Lean.PrivateName

/-!
Replay the local declarations of the checked M5 module graph in a new
kernel environment. The foundation contains pinned external libraries,
including GraphIso and Workspace. The native solver and the two
pinned source libraries can be checked separately under their own
dependency manifests. They do not count towards the local total. A probe can test a subset before
the endpoints have been built. Only a complete run checks the endpoints.
-/

set_option autoImplicit false
open Lean

namespace M5Replay

private def owned (n : Name) : Bool :=
  [`GIModel, `GITheory, `GIReduce, `GIMachine, `Isomorphism, `Integration,
    `Verification].contains n.getRoot

private inductive Scope where
  | project
  | solver
  | source
  deriving BEq

private def Scope.checks (scope : Scope) (n : Name) : Bool :=
  match scope with
  | .project => owned n
  | .solver => [`Workspace, `Maroti].contains n.getRoot && !(`Workspace.Turing).isPrefixOf n
  | .source => n.getRoot == `GraphIso || (`Workspace.Turing).isPrefixOf n

private def required : Array Name := #[
  `GI.CFSG, `GI.FullBound, `GI.FullCorrect, `GI.GeneratesAut, `GI.LogSquaredBudget,
  `GI.log_squared_full_joint_of_cfsg, `GI.log_squared_recount_of_cfsg,
  `GI.log_squared_ranges_of_cfsg,
  `GI.LogSquared.advertised_cost,
  `GI.LogSquared.window_cost,
  `GI.log_squared_explicit_of_cfsg, `GI.log_squared_services_of_cfsg,
  `GI.LogSquared.QuotientChief.uniform, `GI.LogSquared.QuotientChief.Piece.uniform,
  `GI.LogSquared.QuotientChief.Piece.induced,
  `GI.LogSquared.QuotientChief.Piece.projections,
  `GI.LogSquared.QuotientChief.Piece.lands,
  `GI.LogSquared.QuotientChief.Abelian.uniform,
  `GI.LogSquared.QuotientChief.Abelian.values_formula,
  `GI.LogSquared.QuotientChief.Abelian.matrix_formula,
  `GI.LogSquared.QuotientChief.Morphism.uniform,
  `GI.LogSquared.QuotientChief.Piece.aligned,
  `GI.LogSquared.QuotientChief.Orders.uniform,
  `GI.LogSquared.QuotientChief.Calculus.uniform,
  `GI.LogSquared.QuotientChief.Calculus.transport,
  `GI.LogSquared.QuotientChief.Dispatch.uniform,
  `GI.LogSquared.QuotientChief.Morphism.forward_program,
  `GI.LogSquared.StraightLine.uniform,
  `GI.LogSquared.Alphabet.Seven.selector,
  `GI.LogSquared.Alphabet.Seven.uniform,
  `GI.LogSquared.Alphabet.Seven.bounded,
  `GI.LogSquared.Alphabet.Elements.order,
  `GI.LogSquared.Alphabet.Elements.uniform,
  `GI.LogSquared.Alphabet.remaining,
  `GI.LogSquared.Alphabet.NaturalModel.identity,
  `GI.LogSquared.Alphabet.NaturalModel.composition,
  `GI.LogSquared.Alphabet.Elements.identity,
  `GI.LogSquared.Alphabet.Elements.composition,
  `GI.LogSquared.ModuleTest.Action.uniform,
  `GI.LogSquared.ModuleTest.Positive.uniform,
  `GI.LogSquared.ModuleTest.Action.short,
  `GI.LogSquared.ShortDual.SlotInput.correct,
  `GI.LogSquared.ShortDual.SlotInput.rows_iff,
  `GI.LogSquared.ShortDual.SlotInput.minimum,
  `GI.LogSquared.ShortDual.SlotInput.short,
  `GI.LogSquared.ShortDual.uniform,
  `GI.LogSquared.InnerRAM.uniform,
  `GI.LogSquared.MinimalRAM.uniform,
  `GI.LogSquared.QuotientChief.sylow_lift,
  `GI.LogSquared.StraightLine.replace,
  `GI.LogSquared.StraightLine.Evaluate.result,
  `GI.log_squared_vectors_of_cfsg,
  `GI.LogSquared.Wide.Wire.LeafPlay.reach, `GI.LogSquared.double_order,
  `GI.Verification.M5.signatures, `GI.Verification.M5.Signatures,
  `GI.Verification.M5.checked, `GI.Verification.M5.literal_iff,
  `GI.Verification.M5.classification_iff, `GI.Verification.M5.zero_degree,
  `GI.Verification.M5.negative,
  `GI.Verification.M5.degree_independent,
  `GI.Verification.M5.repeated_components,
  `GI.Verification.M5.rigid,
  `GI.Verification.M5.singleton,
  `GI.Verification.M5.insufficient,
  `GI.Verification.M5.trailing,
  `GI.Verification.M5.missing_list,
  `GI.Verification.M5.strict_charge,
  `GI.Verification.M5.memory_charge, `GI.Verification.M5.order_zero,
  `GI.LogSquared.Recount.sameRun, `GI.LogSquared.Recount.recount_iff]

-- Exported and server views may hide bodies, but may not alter a type or
-- introduce declarations that are absent from the private view.
private def readLocal (build : System.FilePath) (n : Name) : IO ModuleData := do
  let file := modToFilePath build n "olean"
  let parts := #[file, OLeanLevel.server.adjustFileName file, OLeanLevel.private.adjustFileName file]
  for part in parts do
    unless (← realPathNormalized part) == part do
      throw (IO.userError s!"Expected a local build product at {part}")
  let dataParts ← readModuleDataParts parts
  let some (data, _) := dataParts.back? | throw (IO.userError s!"No module data for {n}")
  unless data.isModule && data.constNames.size == data.constants.size do
    throw (IO.userError s!"Unexpected module format for {n}")
  let mut table : Std.HashMap Name ConstantInfo := {}
  for c in data.constants do
    if table.contains c.name then throw (IO.userError s!"Duplicate entry {c.name} in {n}")
    table := table.insert c.name c
  for (part, _) in dataParts.take 2 do
    unless part.constNames.size == part.constants.size do
      throw (IO.userError s!"Bad export table in {n}")
    for key in part.constNames, c in part.constants do
      let some actual := table[key]? | throw (IO.userError s!"Unknown export {key} from {n}")
      -- Lean hides the partial implementation of a derived Repr as an
      -- unsafe signature. Neither kind can justify a safe proof.
      let unavailable := actual.isUnsafe || actual.isPartial
      unless c == actual || (c.isAxiom && c.toConstantVal == actual.toConstantVal &&
          c.isUnsafe == unavailable) do
        throw (IO.userError s!"Inconsistent export {key} in {n}")
  return data

/-- Inspect proof terms before private helper names are hidden by imports.
Follow local auxiliary lemmas while retaining the first external edge. -/
private def bodyDependencies (data : ModuleData) (root : Name) : IO NameSet := do
  let some first := data.constants.find? (fun c => privateToUserName c.name == root) |
    throw (IO.userError s!"Missing route theorem {root}")
  unless first.isTheorem do throw (IO.userError s!"Expected theorem {root}")
  let mut stack := #[first.name]
  let mut seen : NameSet := {}
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some info := data.constants.find? (·.name == n) then
      if let some value := info.value? true then
        stack := stack ++ value.getUsedConstants
  return seen

private def uses (data : ModuleData) (root : Name) (targets : Array Name) : IO Unit := do
  let deps ← bodyDependencies data root
  for target in targets do
    unless deps.contains target do throw (IO.userError s!"Missing proof dependency {root} -> {target}")
    IO.println s!"ROUTE {root} -> {target}"

private def inspectRoute (name : Name) (data : ModuleData) : IO Unit := do
  if name == `Integration.LogSquared.StringProvider then
    uses data `GI.Faithful.Window.HJ.provider
      #[`GI.Degree.stringSolver_final, `GI.Faithful.Window.HJ.strings_iff]
  if name == `Integration.LogSquared.Heavy then
    uses data `GI.LogSquared.Wide.Wire.native_programs
      #[`GI.LogSquared.Wide.Wire.LinearPlay.graph_and_explicit,
        `GI.LogSquared.Wide.Wire.CoordinatePlay.StackRead.ProductRead.Query.renderClassified]
  if name == `Isomorphism.LogSquared.GraphRAM.Installed then
    uses data `GI.LogSquared.Wide.Wire.LinearPlay.graph_and_explicit
      #[`GI.LogSquared.Wide.Wire.LinearPlay.graph_and_child,
        `GI.LogSquared.Wide.Wire.LinearPlay.from_screens, `GI.RAM.LogSquaredWindow.cyclic]
  if name == `Isomorphism.LogSquared.Receipt then
    uses data `GI.LogSquared.Recount.squared
      #[`GI.LogSquared.Recount.sameRun, `GI.LogSquared.pointwise_iff]
  if name == `Isomorphism.LogSquared.Range then
    uses data `GI.LogSquared.ranges #[`GI.LogSquared.window_cost, `GI.LogSquared.advertised_cost]
    uses data `GI.LogSquared.consequences
      #[`GI.LogSquared.shifted_cost, `GI.LogSquared.unrestricted_cost]
  if name == `Integration.LogSquared.Main then
    for root in #[`GI.log_squared_full_joint_of_cfsg, `GI.log_squared_explicit_of_cfsg,
                  `GI.log_squared_recount_of_cfsg, `GI.log_squared_ranges_of_cfsg] do
      uses data root #[`GI.Faithful.Window.HJ.provider, `GI.LogSquared.Wide.Wire.native_programs]
    uses data `GI.log_squared_recount_of_cfsg
      #[`GI.LogSquared.Recount.recount_iff, `GI.LogSquared.Recount.squared]
    uses data `GI.log_squared_ranges_of_cfsg #[`GI.LogSquared.ranges, `GI.LogSquared.consequences]
  if name == `Integration.LogSquared.Exports then
    uses data `GI.log_squared_vectors_of_cfsg
      #[`GI.Faithful.Window.HJ.provider, `GI.LogSquared.Wide.Wire.LinearPlay.graph_and_child]
  if name == `Verification.M5Audit then
    uses data `GI.Verification.M5.checked
      #[`GI.log_squared_recount_of_cfsg, `GI.Verification.M5.literal_iff]

private def theoremType (env : Kernel.Environment) (n : Name) : IO Expr := do
  let some (.thmInfo info) := env.find? n | throw (IO.userError s!"Missing theorem {n}")
  unless info.levelParams.isEmpty do throw (IO.userError s!"Unexpected universes on {n}")
  return info.type

private def checkStatement (ty : Expr) (n premise : Name) : IO Unit := do
  let .forallE _ actual result .default := ty |
    throw (IO.userError s!"Missing explicit classification argument of {n}")
  unless actual == mkConst premise && !result.hasLooseBVars do
    throw (IO.userError s!"Changed or dependent classification argument of {n}")
  let mut clause := result
  for ty in [`GI.RAM.Program, `Nat, `Nat] do
    let .app (.app (.const `Exists _) a) (.lam _ b body .default) := clause |
      throw (IO.userError s!"Missing shared existential of {n}")
    unless a == mkConst ty && b == a do
      throw (IO.userError s!"Expected a witness of type {ty}")
    clause := body
  let .app (.app (.const `And _) lhs) rhs := clause |
    throw (IO.userError s!"Expected two clauses after the shared witnesses of {n}")
  for i in [:3] do
    unless lhs.hasLooseBVar i && rhs.hasLooseBVar i do
      throw (IO.userError s!"Unused shared witness at index {i} in {n}")

private def checkProgram (env : Kernel.Environment) (n premise : Name) : IO Unit := do
  checkStatement (← theoremType env n) n premise

/-- Exercise the signature checker with explicit incorrect shapes. The
real endpoints are also given independently restated Lean types. -/
private def controls : IO Unit := do
  let P := mkConst `GI.RAM.Program
  let N := mkConst `Nat
  let A := mkConst `GI.CFSG
  let ex := fun (ty body : Expr) =>
    mkApp2 (mkConst `Exists [.succ .zero]) ty (mkLambda `x .default ty body)
  let lhs := mkApp3 (mkConst `GI.FullBound) (mkBVar 2) (mkBVar 1) (mkBVar 0)
  let rhs := mkApp3 (mkConst `GI.LogSquared.Measured) (mkBVar 2) (mkBVar 1) (mkBVar 0)
  let both := fun body => ex P (ex N (ex N (mkApp2 (mkConst `And) lhs body)))
  let under := fun body => mkForall `h .default A body
  let base := both rhs
  checkStatement (under base) `positive `GI.CFSG
  let split := ex P (mkApp3 (mkConst `GI.LogSquared.Measured)
    (mkBVar 0) (mkBVar 2) (mkBVar 1))
  let win := ex (mkConst `GI.Lang.Program)
    (ex N (mkApp2 (mkConst `GI.Faithful.Window.HJ.Strings) (mkBVar 1) (mkBVar 0)))
  for (label, bad) in [(`differentProgram, under (both split)),
      (`extraSolver, under (mkForall `s .default win base)),
      (`extraGroupFact, under (mkForall `f .default (mkConst `GI.CFSG.Factors) base)),
      (`wrongPremise, mkForall `w .default win base)] do
    let accepted ← try
      checkStatement bad label `GI.CFSG
      pure true
    catch _ => pure false
    if accepted then throw (IO.userError s!"Invalid control accepted: {label}")
  IO.println "M5 signature controls passed."

private def checkEndpoints (env : Kernel.Environment) : IO Unit := do
  unless (← theoremType env `GI.Verification.M5.signatures) ==
      mkConst `GI.Verification.M5.Signatures do
    throw (IO.userError "Missing the independent bundle of public contracts")
  checkProgram env `GI.log_squared_full_joint_of_cfsg `GI.CFSG
  checkProgram env `GI.log_squared_recount_of_cfsg `GI.CFSG
  checkProgram env `GI.log_squared_ranges_of_cfsg `GI.CFSG
  checkProgram env `GI.Verification.M5.checked `GI.Verification.M5.Classification
  let explicitTy ← theoremType env `GI.log_squared_explicit_of_cfsg
  unless explicitTy == mkForall `h .default (mkConst `GI.CFSG)
      (mkConst `GI.LogSquared.Explicit.Uniform) do
    throw (IO.userError "The explicit-action result has changed")
  let .forallE _ prem (.app (.app (.const `And _) ex) leaf) .default ←
    theoremType env `GI.log_squared_services_of_cfsg |
    throw (IO.userError "Unexpected service signature")
  unless prem == mkConst `GI.CFSG && ex == mkConst `GI.LogSquared.Explicit.Uniform &&
      leaf.isForall && leaf.bindingDomain! == mkConst `Nat do
    throw (IO.userError "Check the numerical slot exponent and service premises")

-- A generated theorem can occur in multiple modules or in the foundation.
-- Replay each additional body under a fresh name so the kernel cannot reuse it.
private def fullTheorem (env : Environment) (old : ConstantInfo) : IO ConstantInfo := do
  if !old.isAxiom then return old
  let some idx := env.getModuleIdxFor? old.name |
    throw (IO.userError s!"No origin for hidden body {old.name}")
  let origin := env.header.moduleNames[idx.toNat]!
  let f ← findOLean origin
  let ps ← readModuleDataParts #[f, OLeanLevel.server.adjustFileName f,
    OLeanLevel.private.adjustFileName f]
  let some (data, _) := ps.back? | throw (IO.userError s!"No private data for {origin}")
  let some actual := data.constants.find? (·.name == old.name) |
    throw (IO.userError s!"Missing original declaration {old.name} in {origin}")
  unless actual.isTheorem && !old.isUnsafe && old.toConstantVal == actual.toConstantVal &&
      !actual.type.hasSorry && !(actual.value? true).any (·.hasSorry) do
    throw (IO.userError s!"Unverified exported signature {old.name} in {origin}")
  return actual

private def repeated (old info : ConstantInfo) (fresh : Name) : IO ConstantInfo := do
  let .thmInfo p := info | throw (IO.userError s!"Repeated non-theorem {info.name}")
  unless old.isTheorem && !old.isUnsafe && !old.isPartial do
    throw (IO.userError s!"Declaration kind mismatch for {info.name}")
  if p.value.getUsedConstants.contains p.name then
    throw (IO.userError s!"Self-reference in repeated proof {p.name}")
  unless p.levelParams == old.levelParams && p.type == old.type do
    throw (IO.userError s!"Theorem type mismatch for {info.name}")
  if required.contains p.name then
    throw (IO.userError s!"Repeated checked declaration {p.name}")
  return .thmInfo { p with name := fresh }

-- The upstream graph reduction calls a permutation diagonal GI.diagonal,
-- while our quotient theory uses that name for a subgroup. Respect the
-- module boundary of the provider instead of flattening private imports.
private def bridge : Array Name :=
  #[`GIReduce.Bound.LogSquared.HJ.Signature, `Integration.LogSquared.StringInterface,
    `Integration.LogSquared.StringProvider]

-- The driver issues a complete receipt only after disjoint slices cover
-- the build graph. Earlier slices are imported through their checked views.
private def run (work plan : System.FilePath) (index : Nat) (probe : Bool)
    (scope : Scope := .project) : IO Unit := do
  let project := scope == .project
  if !project && !probe then throw (IO.userError "Library check passed as a project check")
  let build ← realPathNormalized (work / "lib")
  let mut earlier : NameSet := {}
  let mut expected : NameSet := {}
  let mut allNames : NameSet := {}
  let mut pending : Array Name := #[]
  let mut last := 0
  for line in (← IO.FS.lines plan) do
    let [k, raw] := line.splitOn " " | throw (IO.userError s!"Invalid layer line {line}")
    let some layer := k.toNat? | throw (IO.userError s!"Bad layer {k}")
    let n := raw.toName
    unless scope.checks n && !allNames.contains n &&
        (!project || bridge.contains n == (layer == 0)) do
      throw (IO.userError s!"Invalid or repeated local module {n} in layer {layer}")
    allNames := allNames.insert n
    if layer < index then earlier := earlier.insert n
    if layer == index then
      expected := expected.insert n
      pending := pending.push n
    last := max layer last
  if pending.isEmpty then throw (IO.userError "Empty replay layer")
  if project then
    for n in bridge do
      unless allNames.contains n do throw (IO.userError s!"Missing provider module {n}")
  if !probe then
    unless ← (work / "success.json").pathExists do throw (IO.userError "Missing build receipt")
    let mut count := 0
    for raw in (← IO.FS.lines (work / "modules.txt")) do
      let n := raw.toName
      if owned n then
        count := count + 1
        unless allNames.contains n do throw (IO.userError s!"Missing module {n}")
    unless count == allNames.size do throw (IO.userError "Inconsistent layer plan")
    if index == last && !expected.contains `Verification.M5Audit then
      throw (IO.userError "Final layer must contain the full audit")
  let mut needAll : NameSet := {}
  let mut seen : NameSet := {}
  let mut imports : NameSet := {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut modules := 0
  let mut proofs := 0
  let mut aliases := 0
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if seen.contains name then continue
    unless expected.contains name do
      throw (IO.userError s!"Unlisted local module {name}")
    seen := seen.insert name
    modules := modules + 1
    let data ← readLocal build name
    if project then inspectRoute name data
    for imp in data.imports do
      if scope.checks imp.module && !earlier.contains imp.module then
        pending := pending.push imp.module
      else
        unless earlier.contains imp.module || (scope == .solver && imp.module.getRoot == `Aesop) || [`Init, `Lean, `Std, `Mathlib, `GraphIso, `Workspace, `TauCeti, `CFSG, `Maroti, `Certificates].contains imp.module.getRoot do
          throw (IO.userError s!"Unexpected external import {imp.module} in {name}")
        imports := imports.insert imp.module
        if imp.importAll then needAll := needAll.insert imp.module
    for n in data.constNames, info in data.constants do
      unless info.name == n do throw (IO.userError s!"Malformed declaration table in {name}")
      if info.isAxiom then throw (IO.userError s!"Local axiom {n} in {name}")
      if info.type.hasSorry || (info.value? true).any (·.hasSorry) then
        throw (IO.userError s!"Incomplete declaration {n} in {name}")
      if let .thmInfo _ := info then proofs := proofs + 1
      if let some old := decls[n]? then
        let fresh := Name.num (Name.str n "checkedAgain") modules
        if decls.contains fresh then throw (IO.userError s!"Name collision for {fresh}")
        decls := decls.insert fresh (← repeated old info fresh)
        aliases := aliases + 1
      else
        decls := decls.insert n info
  for n in expected do
    unless seen.contains n do throw (IO.userError s!"Unreached local source module {n}")
  let mut foundation : Array Import := #[]
  for n in imports do foundation := foundation.push { module := n, importAll := needAll.contains n }
  IO.println s!"Reading the external foundation, {modules} local modules collected."
  (← IO.getStdout).flush
  let base ← importModules foundation {} (level := .exported)
  for n in base.header.moduleNames do
    if scope.checks n then
      unless earlier.contains n do
        throw (IO.userError s!"Unreplayed local dependency in the foundation: {n}")
      unless (← realPathNormalized (← findOLean n)) == modToFilePath build n "olean" do
        throw (IO.userError s!"Unexpected local dependency path for {n}")
  let kernel := base.toKernelEnv
  for (n, info) in decls do
    let some old := kernel.find? n | continue
    let fresh := Name.str n "checkedAgain"
    if (kernel.find? fresh).isSome || decls.contains fresh then
      throw (IO.userError s!"Name collision for {fresh}")
    decls := (decls.erase n).insert fresh (← repeated (← fullTheorem base old) info fresh)
    aliases := aliases + 1
  if !probe && index == last then
    unless (kernel.find? `GI.Faithful.Window.HJ.provider).isSome do
      throw (IO.userError "No checked string provider in the endpoint layer")
    for n in required do
      unless decls.contains n || (kernel.find? n).isSome do
        throw (IO.userError s!"Missing required declaration {n}")
  IO.println s!"Fresh foundation of {base.header.moduleNames.size} imported modules."
  IO.println s!"Replaying {decls.size} declarations from {modules} modules, including {proofs} theorems."
  IO.println s!"Repeated theorem bodies assigned fresh names: {aliases}."
  (← IO.getStdout).flush
  let checked ← kernel.replay decls
  let mut verified := 0
  let mut omitted := 0
  let mut bodies := 0
  for (n, info) in decls do
    if info.isUnsafe || info.isPartial then
      if let .thmInfo _ := info then throw (IO.userError s!"Skipped theorem {n}")
      omitted := omitted + 1
      continue
    let some actual := checked.find? n | throw (IO.userError s!"Missing replayed declaration {n}")
    unless actual.type == info.type && actual.levelParams == info.levelParams do
      throw (IO.userError s!"Replayed type differs for {n}")
    if let .thmInfo _ := info then
      unless (kernel.find? n).isNone && actual == info do
        throw (IO.userError s!"Theorem body changed or already present for {n}")
      bodies := bodies + 1
    verified := verified + 1
  unless verified + omitted == decls.size && bodies == proofs do
    throw (IO.userError "Incomplete declaration or theorem coverage")
  IO.println s!"Verified {verified} declarations, including all {bodies} theorem bodies."
  IO.println s!"Standard replay omitted {omitted} unsafe or partial non-theorems."
  if scope == .solver && expected.contains `Workspace.Degree.StringFinal &&
      !decls.contains `GI.Degree.stringSolver_final then
    throw (IO.userError "Missing upstream solver proof")
  if project && index == 0 && !decls.contains `GI.Faithful.Window.HJ.provider then
    throw (IO.userError "Missing provider theorem in the first layer")
  if !probe && index == last then
    checkEndpoints checked
    IO.println "M5 common-program endpoint checks passed."
  let mode := match scope with
    | .project => if probe then "PROBE" else "CHECKED"
    | .source => "SOURCES"
    | .solver => "SOLVER"
  IO.println s!"{mode} layer {index} modules {modules} verified {verified} proofs {bodies} omitted {omitted} aliases {aliases}"

def replay (work : System.FilePath) (layer : String) (probe : Option String) : IO Unit := do
  unless Lean.versionString == "4.36.0" do throw (IO.userError "Expected Lean 4.36.0")
  controls
  initSearchPath (← findSysroot)
  let some index := layer.toNat? | throw (IO.userError s!"Invalid layer {layer}")
  let plan := probe.map System.FilePath.mk |>.getD (work / "layers.txt")
  run work plan index probe.isSome

def dependency (work : System.FilePath) (layer plan : String) (solver : Bool) : IO Unit := do
  unless Lean.versionString == "4.36.0" do throw (IO.userError "Expected Lean 4.36.0")
  initSearchPath (← findSysroot)
  let some index := layer.toNat? | throw (IO.userError s!"Invalid layer {layer}")
  run work plan index true (if solver then .solver else .source)

end M5Replay

def main (args : List String) : IO Unit :=
  match args with
  | [work, "--slice", layer] => M5Replay.replay work layer none
  | [work, "--probe", layer, plan] => M5Replay.replay work layer (some plan)
  | [work, "--solver", layer, plan] => M5Replay.dependency work layer plan true
  | [work, "--source", layer, plan] => M5Replay.dependency work layer plan false
  | _ => throw (IO.userError "Expected WORK --slice N or WORK --probe/--source/--solver N PLAN")
