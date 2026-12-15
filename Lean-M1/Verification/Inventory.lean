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

run_cmd do
  let env ← getEnv
  let content ← IO.FS.readFile "Verification/premises.tsv"
  let mut count := 0
  let mut seenQuarticModels := false
  let mut seenQuarticMain := false
  for line in (content.splitOn "\n").drop 1 do
    if line.isEmpty then continue
    let fields := (line.splitOn "\t").toArray
    unless fields.size == 8 do throwError "Malformed premise row: {line}"
    let key := fields[0]!
    let state := fields[2]!
    let mod := fields[4]!.toName
    let decl := fields[5]!.toName
    if key == "QuarticModelsOnly" then
      if seenQuarticModels then throwError "Duplicate QuarticModelsOnly row"
      seenQuarticModels := true
    if key == "QuarticMain" then
      if seenQuarticMain then throwError "Duplicate QuarticMain row"
      seenQuarticMain := true
    if state == "open" then
      if key == "Main" && env.contains `GI.main then
        throwError "Review GI.main and update the premise register"
      if key == "ModelsOnly" && env.contains `GI.main_of_models then
        throwError "Review GI.main_of_models and update the premise register"
      if key == "QuarticModelsOnly" && env.contains `GI.quartic_main_of_models then
        throwError "Review GI.quartic_main_of_models and update the premise register"
      if key == "QuarticMain" && env.contains `GI.quartic_main then
        throwError "Review GI.quartic_main and update the premise register"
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
    if key == "QuarticModelsOnly" then
      let some (.thmInfo t) := env.find? decl | throwError "Expected a quartic theorem"
      let .forallE _ arg body .default := t.type |
        throwError "Expected one explicit classification assumption"
      unless decl == `GI.quartic_main_of_models && t.levelParams.isEmpty &&
          arg == mkConst `GI.CFSG &&
          body == mkConst `GI.UniformQuarticGI && state == "conditional" do
        throwError "Only GI.CFSG may precede GI.UniformQuarticGI"
    if key == "QuarticMain" then
      let some (.thmInfo t) := env.find? decl | throwError "Expected a quartic main theorem"
      unless decl == `GI.quartic_main && t.levelParams.isEmpty &&
          t.type == mkConst `GI.UniformQuarticGI && state == "closed" do
        throwError "GI.quartic_main must have type GI.UniformQuarticGI without parameters"
    count := count + 1
  unless seenQuarticModels && seenQuarticMain do
    throwError "Both QuarticModelsOnly and QuarticMain must occur in the premise register"
  unless count > 0 do throwError "Empty premise inventory"
  logInfo m!"Checked evidence for {count} proof obligations."

/- Only the final implication can close the M1 target. A definition with the
same type, an implication with an extra binder or a proof of a weaker
problem may not serve as evidence. The hypothesis and conclusion have
independent literal expansions in CFSGAudit and FPTAudit. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for n in [`GI.CFSG, `GI.UniformFPTGI] do
    let some (.defnInfo d) := env.find? n | throwError "Expected an explicit definition {n}"
    unless d.levelParams.isEmpty && d.type == mkSort .zero do
      throwError "The public proposition {n} has implicit parameters"
  let rows ← IO.FS.readFile "Verification/explorer/fpt.tsv"
  let mut count : Nat := 0
  let mut seen := false
  let mut localScope : Array Name := #[]
  let mut detached : Array Name := #[]
  let mut otherScope : Array Name := #[]
  let mut linked : Std.HashSet String := {}
  linked := linked.insert "Catalog"
  let mut progress := true
  let graph := (rows.splitOn "\n").drop 1
  while progress do
    progress := false
    for line in graph do
      if line.isEmpty then continue
      let fields := (line.splitOn "\t").toArray
      unless fields.size == 9 do throwError "Malformed FPT row {line}"
      if linked.contains fields[0]! then continue
      if (fields[3]!.splitOn ",").any (fun dep => linked.contains dep) then
        linked := linked.insert fields[0]!
        progress := true
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for line in (rows.splitOn "\n").drop 1 do
    if line.isEmpty then continue
    let fields := (line.splitOn "\t").toArray
    unless fields.size == 9 do throwError "Malformed FPT row {line}"
    let key := fields[0]!
    let state := fields[4]!
    if key == "Main" then
      if seen then throwError "Duplicate M1 target"
      seen := true
      if env.contains `GI.fpt_of_cfsg then
        let some (.thmInfo t) := env.find? `GI.fpt_of_cfsg |
          throwError "GI.fpt_of_cfsg must be a theorem"
        let .forallE _ arg body .default := t.type |
          throwError "Expected one explicit classification hypothesis"
        unless t.levelParams.isEmpty && arg == mkConst `GI.CFSG &&
            body == mkConst `GI.UniformFPTGI &&
            fields[6]!.toName == `GI.fpt_of_cfsg && state == "conditional" do
          throwError "M1 must have precisely the type GI.CFSG → GI.UniformFPTGI"
      else
        unless state == "open" do throwError "M1 has no theorem"
    if state == "open" then
      unless fields[5]!.isEmpty && fields[6]!.isEmpty do
        throwError "Open item {key} has evidence"
      continue
    unless state == "closed" || state == "conditional" do throwError "Unknown FPT state {state}"
    let decl := fields[6]!.toName
    let some idx := env.getModuleIdxFor? decl | throwError "Unknown FPT declaration {decl}"
    let actual := env.header.moduleNames[idx.toNat]!
    unless actual == fields[5]!.toName do throwError "Source mismatch for {decl} in {key}"
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {key}"
    if state == "closed" && !(key == "Catalog" && decl == `GI.CFSG) then
      localScope := localScope.push decl
    else if !linked.contains key then
      detached := detached.push decl
    else
      otherScope := otherScope.push decl
    count := count + 1
  unless seen do throwError "Missing M1 target"
  logInfo m!"Checked {count} FPT declaration links and the M1 status."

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
  -- from Catalog, then reuse their closure for the remaining evidence.
  let roots := [`GIModel, `GITheory, `GIReduce, `GIMachine, `Isomorphism]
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
        if scope == "detached" && n == `GI.CFSG then
          throwError "Missing dependency path from Catalog to {target}"
        if scope == "green" && n == `GI.CFSG then
          throwError "Mark {target} as conditional because it depends on GI.CFSG"
        checked := checked.insert n
        let some idx := env.getModuleIdxFor? n | continue
        let mod := env.header.moduleNames[idx.toNat]!
        unless roots.any (fun r => r.isPrefixOf mod) do continue
        let some info := env.find? n | throwError "Missing local declaration {n}"
        total := total + 1
        for dep in info.getUsedConstantsAsSet do
          if !checked.contains dep then pending := pending.push dep
  logInfo m!"Checked the classification scope of {total} local declarations across all three registers."
