import Lean
import GIModel
import GITheory
import GIReduce
import GIMachine
import Isomorphism

/-!
# Validate links between the manuscript and checked declarations

The script checks existence and source provenance. Mathematical agreement
between a statement and its anchor still requires the indicated audit.
-/

open Lean

-- A closed definition describes the intermediate factor hypothesis.
-- The reductions from classification remain conditional.
private def endpointRows : List (String × Name × String) :=
  [("SingleExponentialSpec", `GI.uniform_single_exponential_iff_rows, "closed"),
   ("SingleExponentialFactor", `GI.single_exponential_factor, "closed"),
   ("SingleExponentialMeasured", `GI.SingleExponential.iff_actual_rows, "closed"),
   ("SingleExponentialPadding", `GI.SingleExponential.budget_cutoff_normalized, "closed"),
   ("SingleExponentialNormalize", `GI.UniformSingleExponentialGI.normalized, "closed"),
   ("SingleExponentialEvaluator", `GI.SingleExponentialEvaluator.pointwise_iff, "closed"),
   ("SingleExponentialJoint", `GI.UniformSingleExponentialGI.joint, "closed"),
   ("SingleExponentialScale", `GI.SingleExponential.request_le_work_pow, "closed"),
   ("SingleExponentialShort", `GI.RAM.SingleExponentialWindow.small_scaled, "closed"),
   ("SingleExponentialTree", `GI.SingleExponential.tree_cost, "closed"),
   ("SingleExponentialComposition", `GI.SingleExponential.combined_work, "closed"),
   ("SingleExponentialFirst", `GI.SingleExponential.Table.reduction_metered, "conditional"),
   ("SingleExponentialForest", `GI.Auxiliary.SingleExponential.Forest.Tree.Path.normalize, "closed"),
   ("SingleExponentialDelay", `GI.Auxiliary.SingleExponential.Recursion.Delay.saving, "closed"),
   ("SingleExponentialSmallTable", `GI.RAM.Auxiliary.SingleExponential.SmallTable.Visible.physical, "closed"),
   ("SingleExponentialResidue", `GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared.Reduction.Engine.firstReport, "conditional"),
   ("SingleExponentialLayer", `GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared.Reduction.Engine.higherReport, "conditional"),
   ("SingleExponentialPhysical", `GI.SingleExponential.physical_components, "conditional"),
   ("SingleExponentialFromComponents", `GI.SingleExponential.of_component_engine, "conditional"),
   ("SingleExponentialSpan", `GI.RAM.Auxiliary.SingleExponential.Double.Realizes.physical, "conditional"),
   ("SingleExponentialVisit", `GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared.Tests.physical, "conditional"),
   ("SingleExponentialDouble", `GI.RAM.Auxiliary.SingleExponential.Double.Site.Process.physical, "conditional"),
   ("SingleExponentialOrdinary", `GI.SingleExponential.Frames.installed_resources, "conditional"),
   ("SingleExponentialFromSpan", `GI.SingleExponential.of_physical_auxiliary, "conditional"),
   ("SingleExponentialAssembly", `GI.SingleExponential.of_ordinary_affine, "conditional"),
   ("SingleExponentialComponentEngine", `GI.SingleExponential.installedEngine_renders, "closed"),
   ("SingleExponentialPencils", `GI.RAM.Auxiliary.SingleExponential.Components.Part.pencils_renders, "closed"),
   ("SingleExponentialFieldBranches", `GI.RAM.Auxiliary.SingleExponential.Components.Arrows.pencilRead, "closed"),
   ("SingleExponentialInstalled", `GI.SingleExponential.installedSolver_physical, "closed"),
   ("SingleExponentialFactorBound", `GI.single_exponential_of_factors, "conditional"),
   ("SingleExponentialModelsOnly", `GI.single_exponential_of_cfsg, "conditional"),
   ("SingleExponentialExplicit", `GI.single_exponential_explicit_of_cfsg, "conditional"),
   ("SingleExponentialRun", `GI.single_exponential_run_of_cfsg, "conditional"),
   ("SingleExponentialRegression", `GI.single_exponential_regression_of_cfsg, "conditional"),
   ("SingleExponentialMain", `GI.single_exponential_joint_of_cfsg, "conditional"),
   ("EnumerationSpec", `GI.uniform_enumeration_iff_rows, "closed"),
   ("EnumerationMeasured", `GI.Enumeration.iff_actual_rows, "closed"),
   ("EnumerationPadding", `GI.Enumeration.budget_internal, "closed"),
   ("EnumerationFactor", `GI.enumeration_factor, "closed"),
   ("EnumerationLabelAction", `GI.RAM.First.Quartic.Inflation.Affine.Terminal.labels_visible, "conditional"),
   ("EnumerationAssembly", `GI.Enumeration.of_fixed, "conditional"),
   ("EnumerationFixed", `GI.RAM.First.Quartic.Inflation.Affine.Terminal.fixed_visible, "conditional"),
   ("EnumerationFactorBound", `GI.enumeration_of_factors, "conditional"),
   ("EnumerationModelsOnly", `GI.enumeration_of_cfsg, "conditional"),
   ("EnumerationNormalize", `GI.UniformEnumerationGI.normalized, "closed"),
   ("EnumerationExplicit", `GI.enumeration_explicit_of_cfsg, "conditional"),
   ("EnumerationEvaluator", `GI.EnumerationEvaluator.pointwise_iff, "closed"),
   ("EnumerationRun", `GI.enumeration_run_of_cfsg, "conditional"),
   ("EnumerationMain", `GI.enumeration_joint_of_cfsg, "conditional"),
   ("EnumerationCatalogueBound", `GI.enumeration_of_catalogue, "conditional"),
   ("EnumerationCatalogue", `GI.enumeration_explicit_of_catalogue, "conditional"),
   ("EnumerationCatalogueRun", `GI.enumeration_run_of_catalogue, "conditional"),
   ("EnumerationCatalogueJoint", `GI.enumeration_joint_of_catalogue, "conditional"),
   ("EnumerationFPT", `GI.fpt_of_cfsg, "conditional"),
   ("QuarticFactorSpec", `GI.CFSG.Factors, "closed"),
   ("QuarticFactors", `GI.CFSG.factors, "conditional"),
   ("QuarticFactorBound", `GI.quartic_of_factors, "conditional"),
   ("QuarticModelsOnly", `GI.quartic_of_cfsg, "conditional"),
   ("QuarticNormalize", `GI.UniformQuarticGI.normalized, "closed"),
   ("QuarticExplicit", `GI.quartic_explicit_of_cfsg, "conditional"),
   ("QuarticEvaluator", `GI.QuarticEvaluator.pointwise_iff, "closed"),
   ("QuarticRun", `GI.quartic_run_of_cfsg, "conditional"),
   ("QuarticMain", `GI.quartic_joint_of_cfsg, "conditional"),
   ("QuarticCatalogueBound", `GI.quartic_of_catalogue, "conditional"),
   ("QuarticCatalogue", `GI.quartic_explicit_of_catalogue, "conditional"),
   ("QuarticCatalogueRun", `GI.quartic_run_of_catalogue, "conditional"),
   ("QuarticWindow", `GI.polynomial_window_of_uniform_quartic, "closed")]

private def proofEdges (c : ConstantInfo) : Array Name := Id.run do
  let mut ds := c.type.getUsedConstants
  if let some v := c.value? (allowOpaque := true) then ds := ds ++ v.getUsedConstants
  match c with
  | .inductInfo i => return ds ++ (i.all ++ i.ctors).toArray
  | .ctorInfo i => return ds.push i.induct
  | .recInfo r =>
    ds := ds ++ r.all.toArray
    for rule in r.rules do
      ds := (ds.push rule.ctor) ++ rule.rhs.getUsedConstants
    return ds
  | _ => return ds

private def checkEndpoints (env : Environment) : Elab.Command.CommandElabM Unit := do
  for n in [`GI.single_exponential_main, `GI.single_exponential_explicit,
      `GI.single_exponential_run, `GI.enumeration_main, `GI.enumeration_explicit, `GI.enumeration_run,
      `GI.quartic_main, `GI.quartic_explicit, `GI.quartic_run] do
    if env.contains n then throwError "Review {n} before changing the conditional target"
  for n in [`GI.UniformSingleExponentialGI, `GI.UniformEnumerationGI, `GI.UniformQuarticGI, `GI.CFSG.Factors] do
    let some (.defnInfo d) := env.find? n | throwError "Missing proposition {n}"
    unless d.levelParams.isEmpty && d.type == mkSort .zero && d.safety == .safe do
      throwError "Expected a closed proposition defining {n}"
  for (target, pointwise) in [
      (`GI.single_exponential_joint_of_cfsg, `GI.SingleExponentialEvaluator.pointwise_iff),
      (`GI.enumeration_joint_of_cfsg, `GI.EnumerationEvaluator.pointwise_iff),
      (`GI.quartic_joint_of_cfsg, `GI.QuarticEvaluator.pointwise_iff)] do
    let some (.thmInfo main) := env.find? target |
      throwError "Missing joint theorem {target}"
    let .forallE _ arg goal .default := main.type | throwError "Missing classification premise"
    unless main.levelParams.isEmpty && arg == mkConst `GI.CFSG && !goal.hasLooseBVars do
      throwError "{target} requires exactly the local classification statement"
    -- Remove the same three binders on each side. This compares the clauses
    -- with the same bound variables for the program and both exponents.
    let some (.thmInfo equiv) := env.find? pointwise |
      throwError "Missing pointwise evaluator equivalence"
    let mut joint := goal
    let mut point := equiv.type
    for ty in [mkConst `GI.RAM.Program, mkConst `Nat, mkConst `Nat] do
      let .app (.app (.const `Exists _) a) (.lam _ b x .default) := joint |
        throwError "Expected the three shared witnesses"
      let .forallE _ t y .default := point | throwError "Expected the three evaluator arguments"
      unless a == ty && b == ty && t == ty do throwError "Unexpected witness type"
      joint := x
      point := y
    let .app (.app (.const `And []) left) right := joint | throwError "Expected both clauses of {target}"
    unless point == mkApp2 (mkConst `Iff) left right do throwError "Changed specifications for {target}"

  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut pending := #[`GI.SingleExponentialEvaluator.evaluator_iff,
    `GI.EnumerationEvaluator.evaluator_iff, `GI.QuarticEvaluator.evaluator_iff]
  for (_, n, _) in endpointRows do
    if n != `GI.CFSG.Factors then
      let some (.thmInfo t) := env.find? n | throwError "Missing theorem {n}"
      unless t.levelParams.isEmpty do throwError "Unexpected universe parameters on {n}"
    for ax in ← collectAxioms n do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {n}"
    pending := pending.push n
  -- Include imported opaque values and recursor rules on all routes.
  let mut visited : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if visited.contains n then continue
    visited := visited.insert n
    let some c := env.find? n | throwError "Missing dependency {n}"
    if c.isUnsafe || c.isPartial then throwError "Unsafe or partial dependency {n}"
    if let .axiomInfo _ := c then
      unless allowed.contains n do throwError "Unexpected reachable axiom {n}"
    if n == `GI.Simple.ExplicitClassification then throwError "Legacy classification premise"
    for dep in proofEdges c do
      if !visited.contains dep then pending := pending.push dep
  logInfo m!"Checked the single-exponential theorem, both enumeration routes and {visited.size} reachable declarations."

run_cmd do
  let env ← getEnv
  let content ← IO.FS.readFile "Verification/pp.tsv"
  let mut count := 0
  for line in (content.splitOn "\n").drop 1 do
    if line.isEmpty then continue
    let fields := (line.splitOn "\t").toArray
    unless fields.size == 10 do throwError "Malformed mapping: {line}"
    let anchor := fields[1]!
    let source := fields[2]!
    let decl := fields[3]!
    if source.isEmpty && decl.isEmpty then continue
    unless source.endsWith ".lean" do throwError "Missing Lean source for {anchor}"
    let mod := ((source.dropEnd 5).toString.replace "/" ".").toName
    let some idx := env.getModuleIdxFor? decl.toName |
      throwError "No checked declaration {decl} for {anchor}"
    let actual := env.header.moduleNames[idx.toNat]!
    unless mod == actual do throwError "{decl} belongs to {actual}, expected {mod}"
    for audit in fields[8]!.splitOn "," do
      unless ← System.FilePath.pathExists s!"Verification/{audit}.lean" do
        throwError "Missing audit {audit} for {anchor}"
    count := count + 1
  unless count > 0 do throwError "Empty declaration inventory"
  logInfo m!"Checked {count} declaration links and their originating modules."

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let content ← IO.FS.readFile "Verification/premises.tsv"
  let mut count := 0
  let mut seen : Std.HashSet String := {}
  for line in (content.splitOn "\n").drop 1 do
    if line.isEmpty then continue
    let fields := (line.splitOn "\t").toArray
    unless fields.size == 8 do throwError "Malformed premise row: {line}"
    let key := fields[0]!
    let state := fields[2]!
    let mod := fields[4]!.toName
    let decl := fields[5]!.toName
    if seen.contains key then throwError "Duplicate premise row {key}"
    seen := seen.insert key
    if let some (_, target, status) := endpointRows.find? (fun r => r.1 == key) then
      unless decl == target && state == status do throwError "Expected {status} {target} for {key}"
    if state == "open" then
      unless fields[4]!.isEmpty && fields[5]!.isEmpty do throwError "Open item {key} has evidence"
      if key == "SingleExponentialMain" && env.contains `GI.single_exponential_joint_of_cfsg then
        throwError "Audit the single-exponential endpoint and update the premise register"
      if key == "Main" && env.contains `GI.main then
        throwError "Review GI.main and update the premise register"
      if key == "ModelsOnly" && env.contains `GI.main_of_models then
        throwError "Review GI.main_of_models and update the premise register"
      continue
    unless state == "conditional" || state == "closed" do throwError "Bad state for {key}"
    let some idx := env.getModuleIdxFor? decl |
      throwError "Missing evidence {decl} for {key}"
    let actual := env.header.moduleNames[idx.toNat]!
    unless mod == actual do throwError "{decl} belongs to {actual}, expected {mod}"
    if key == "ModelsOnly" then
      let some (.thmInfo t) := env.find? decl | throwError "Expected a theorem"
      let .forallE _ arg body _ := t.type | throwError "Missing the classification assumption"
      unless decl == `GI.main_of_models &&
          arg == mkConst `GI.CFSG &&
          body == mkConst `GI.UniformGI && state == "conditional" do
        throwError "The earlier graph implication may assume only GI.CFSG"
    if key == "Main" then
      let some (.thmInfo t) := env.find? decl | throwError "Expected main theorem"
      unless decl == `GI.main && t.type == mkConst `GI.UniformGI && state == "closed" do
        throwError "The main theorem must have type GI.UniformGI without parameters"
    if key == "SingleExponentialModelsOnly" then
      let some (.thmInfo t) := env.find? decl | throwError "Expected a single-exponential theorem"
      let .forallE _ arg body .default := t.type |
        throwError "Expected one explicit classification assumption"
      unless decl == `GI.single_exponential_of_cfsg && t.levelParams.isEmpty &&
          arg == mkConst `GI.CFSG &&
          body == mkConst `GI.UniformSingleExponentialGI && state == "conditional" do
        throwError "Only GI.CFSG may precede GI.UniformSingleExponentialGI"
    if key == "SingleExponentialExplicit" then
      let some (.thmInfo t) := env.find? decl | throwError "Expected a theorem on exact budgets"
      let some (.thmInfo norm) := env.find? `GI.UniformSingleExponentialGI.normalized |
        throwError "Missing normalization theorem"
      let .forallE _ src conclusion .default := norm.type | throwError "Missing normalization input"
      let .forallE _ arg body .default := t.type | throwError "Missing classification input"
      unless decl == `GI.single_exponential_explicit_of_cfsg && t.levelParams.isEmpty &&
          src == mkConst `GI.UniformSingleExponentialGI && arg == mkConst `GI.CFSG &&
          body == conclusion && body.isAppOf `Exists && state == "conditional" do
        throwError "The normalized result must have exactly the GI.CFSG premise"
    if key == "EnumerationModelsOnly" then
      let some (.thmInfo t) := env.find? decl | throwError "Expected a enumeration theorem"
      let .forallE _ arg body .default := t.type |
        throwError "Expected one explicit classification assumption"
      unless decl == `GI.enumeration_of_cfsg && t.levelParams.isEmpty &&
          arg == mkConst `GI.CFSG &&
          body == mkConst `GI.UniformEnumerationGI && state == "conditional" do
        throwError "Only GI.CFSG may precede GI.UniformEnumerationGI"
    if key == "EnumerationExplicit" then
      let some (.thmInfo t) := env.find? decl | throwError "Expected a theorem on exact budgets"
      let some (.thmInfo norm) := env.find? `GI.UniformEnumerationGI.normalized |
        throwError "Missing normalization theorem"
      let .forallE _ src conclusion .default := norm.type | throwError "Missing normalization input"
      let .forallE _ arg body .default := t.type | throwError "Missing classification input"
      unless decl == `GI.enumeration_explicit_of_cfsg && t.levelParams.isEmpty &&
          src == mkConst `GI.UniformEnumerationGI && arg == mkConst `GI.CFSG &&
          body == conclusion && body.isAppOf `Exists && state == "conditional" do
        throwError "The normalized result must have exactly the GI.CFSG premise"
    if key == "QuarticModelsOnly" then
      let some (.thmInfo t) := env.find? decl | throwError "Expected a quartic theorem"
      let .forallE _ arg body .default := t.type |
        throwError "Expected one explicit classification assumption"
      unless decl == `GI.quartic_of_cfsg && t.levelParams.isEmpty &&
          arg == mkConst `GI.CFSG &&
          body == mkConst `GI.UniformQuarticGI && state == "conditional" do
        throwError "Only GI.CFSG may precede GI.UniformQuarticGI"
    if key == "QuarticExplicit" then
      let some (.thmInfo t) := env.find? decl | throwError "Expected a theorem on exact budgets"
      let some (.thmInfo norm) := env.find? `GI.UniformQuarticGI.normalized |
        throwError "Missing normalization theorem"
      let .forallE _ src conclusion .default := norm.type | throwError "Missing normalization input"
      let .forallE _ arg body .default := t.type | throwError "Missing classification input"
      unless decl == `GI.quartic_explicit_of_cfsg && t.levelParams.isEmpty &&
          src == mkConst `GI.UniformQuarticGI && arg == mkConst `GI.CFSG &&
          body == conclusion && body.isAppOf `Exists && state == "conditional" do
        throwError "The normalized result must have exactly the GI.CFSG premise"
    count := count + 1
  for (key, _, _) in endpointRows do
    unless seen.contains key do throwError "Missing premise row {key}"
  checkEndpoints env
  unless count > 0 do throwError "Empty premise inventory"
  logInfo m!"Checked evidence for {count} proof obligations."

/- Validate the current proof map and check the FPT consequence separately.
The graph records a single classification input. The three program and
exponent binders of the final theorem are checked in checkEndpoints. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for n in [`GI.CFSG, `GI.UniformFPTGI] do
    let some (.defnInfo d) := env.find? n | throwError "Expected an explicit definition {n}"
    unless d.levelParams.isEmpty && d.type == mkSort .zero do
      throwError "The public proposition {n} has implicit parameters"
  let some (.thmInfo fpt) := env.find? `GI.fpt_of_cfsg |
    throwError "Expected the FPT consequence"
  let .forallE _ premise conclusion .default := fpt.type |
    throwError "Missing classification input to FPT"
  unless fpt.levelParams.isEmpty && premise == mkConst `GI.CFSG &&
      conclusion == mkConst `GI.UniformFPTGI do
    throwError "The FPT consequence may only assume the classification"
  let rows ← IO.FS.readFile "Verification/explorer/current.tsv"
  let mut count : Nat := 0
  let mut seen := false
  let mut localScope : Array Name := #[]
  let mut detached : Array Name := #[]
  let mut otherScope : Array Name := #[]
  let mut linked : Std.HashSet String := {}
  linked := linked.insert "Classification"
  let mut progress := true
  let graph := (rows.splitOn "\n").drop 1
  while progress do
    progress := false
    for line in graph do
      if line.isEmpty then continue
      let fields := (line.splitOn "\t").toArray
      unless fields.size == 9 do throwError "Malformed proof row {line}"
      if linked.contains fields[0]! then continue
      if (fields[3]!.splitOn ",").any (fun dep => linked.contains dep) then
        linked := linked.insert fields[0]!
        progress := true
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for line in (rows.splitOn "\n").drop 1 do
    if line.isEmpty then continue
    let fields := (line.splitOn "\t").toArray
    unless fields.size == 9 do throwError "Malformed proof row {line}"
    let key := fields[0]!
    let state := fields[4]!
    if key == "Main" then
      if seen then throwError "Duplicate endpoint"
      seen := true
      unless fields[6]!.toName == `GI.single_exponential_joint_of_cfsg && state == "conditional" do
        throwError "The current graph must end at the joint single-exponential theorem"
    if key == "Classification" then
      unless state == "hypothesis" && fields[6]!.toName == `GI.CFSG do
        throwError "Expected the local classification at the only hypothesis node"
    else
      unless state == "closed" || state == "conditional" do
        throwError "No other external premise is allowed in the finished graph at {key}"
    let decl := fields[6]!.toName
    let some idx := env.getModuleIdxFor? decl | throwError "Unknown proof declaration {decl}"
    let actual := env.header.moduleNames[idx.toNat]!
    unless actual == fields[5]!.toName do throwError "Source mismatch for {decl} in {key}"
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {key}"
    if state == "closed" then
      localScope := localScope.push decl
    else if !linked.contains key then
      detached := detached.push decl
    else
      otherScope := otherScope.push decl
    count := count + 1
  unless seen do throwError "Missing joint theorem"
  logInfo m!"Checked {count} declaration links in the current proof graph."

  -- The premise register also records earlier reductions. The PP mapping
  -- may point to a partial result. Neither may use the old hypothesis.
  -- Only a full mathematical check in the PP register claims closure.
  let previous ← IO.FS.readFile "Verification/premises.tsv"
  for line in (previous.splitOn "\n").drop 1 do
    if line.isEmpty then continue
    let fields := (line.splitOn "\t").toArray
    let state := fields[2]!
    if state == "open" then continue
    let decl := fields[5]!.toName
    -- This row names the definition of the factor hypothesis. The
    -- theorems using or supplying it still pass through the scope check.
    if fields[0]! == "QuarticFactorSpec" && decl == `GI.CFSG.Factors then continue
    if state == "closed" then
      localScope := localScope.push decl
    else
      otherScope := otherScope.push decl
  let links ← IO.FS.readFile "Verification/pp.tsv"
  for line in (links.splitOn "\n").drop 1 do
    if line.isEmpty then continue
    let fields := (line.splitOn "\t").toArray
    if fields[3]!.isEmpty then continue
    let decl := fields[3]!.toName
    if fields[4]! == "checked" then
      localScope := localScope.push decl
    else
      otherScope := otherScope.push decl

  -- A record may carry the classification proof even when the theorem
  -- has no explicit CFSG binder. Traverse the types and bodies of all
  -- local constants. Start with green results and nodes lacking a path
  -- from Classification, then reuse their closure for the remaining evidence.
  let roots := [`GIModel, `GITheory, `GIReduce, `GIMachine, `Isomorphism]
  let inputs := [`GI.CFSG, `GI.CFSG.Factors, `GI.Simple.ExceptionalBridge.CatalogSchreier]
  let mut checked : Std.HashSet Name := {}
  let mut total : ℕ := 0
  for (scope, targets) in [("green",localScope), ("detached",detached), ("linked",otherScope)] do
    for target in targets do
      let mut pending := #[target]
      while !pending.isEmpty do
        let n := pending.back!
        pending := pending.pop
        if checked.contains n then continue
        if n == `GI.Simple.ExplicitClassification then
          throwError "Legacy classification premise in the dependencies of {target}"
        if scope == "detached" && inputs.contains n then
          throwError "Missing dependency path from Classification to {target}"
        if scope == "green" && inputs.contains n then
          throwError "Check the unpaid classification input {n} in the proof of {target}"
        checked := checked.insert n
        let some idx := env.getModuleIdxFor? n | continue
        let mod := env.header.moduleNames[idx.toNat]!
        unless roots.any (fun r => r.isPrefixOf mod) do continue
        let some info := env.find? n | throwError "Missing local declaration {n}"
        total := total + 1
        for dep in info.getUsedConstantsAsSet do
          if !checked.contains dep then pending := pending.push dep
  logInfo m!"Checked the classification scope of {total} local declarations across all three registers."
