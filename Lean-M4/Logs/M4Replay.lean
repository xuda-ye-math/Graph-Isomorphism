import Lean.CoreM
import Lean.Replay
import Lean.Util.Sorry

/-!
# M4 kernel replay of the compact graph isomorphism libraries

Run from the compact project after building all eight libraries. Read their
full declaration tables, including private proof bodies. Only the supporting
Lean and Mathlib modules and their dependencies enter the initial environment.
Each joint statement must bind the same program and exponents for both
specifications. The checked implication takes the explicit classification
statement as its only premise. The previous two milestones are checked
against their own evaluators.
-/

set_option autoImplicit false

open Lean

namespace CompactReplay

private def libraries : Array (Name × System.FilePath × Nat) := #[
  (`GIModel, ".", 17), (`GITheory, ".", 2359), (`GIReduce, ".", 3374),
  (`GIMachine, ".", 1546), (`Isomorphism, ".", 3725),
  (`GraphIso, "External/graph-iso-lean", 300),
  (`TauCeti, "External/tau-ceti", 38), (`CFSG, "External/cfsg", 11)]

private def owned (n : Name) : Bool :=
  libraries.any fun lib => lib.1 == n.getRoot

-- Count each root file as a module, including GraphIso.lean.
private def inventory : IO NameSet := do
  let mut names : NameSet := {}
  for (root, src, expected) in libraries do
    let mut files ← (src / root.toString).walkDir
    let entry := modToFilePath src root "lean"
    if ← entry.pathExists then files := files.push entry
    let mut count := 0
    for file in files do
      if file.extension != some "lean" then continue
      let n ← moduleNameOfFileName file (some src)
      unless n.getRoot == root && !names.contains n do
        throw (IO.userError s!"Unexpected or repeated source module {n}")
      names := names.insert n
      count := count + 1
    unless count == expected do
      throw (IO.userError s!"Expected {expected} modules in {root}, found {count}")
  return names

private def readLocal (build : System.FilePath) (n : Name) : IO ModuleData := do
  let file := modToFilePath build n "olean"
  let split := [`GraphIso, `TauCeti, `CFSG].contains n.getRoot
  let mut parts := #[file]
  if split then
    parts := parts.push (OLeanLevel.server.adjustFileName file)
    parts := parts.push (OLeanLevel.private.adjustFileName file)
  for part in parts do
    unless (← realPathNormalized part) == part do
      throw (IO.userError s!"Expected a local build product at {part}")
  let dataParts ← readModuleDataParts parts
  let some (data, _) := dataParts.back? | throw (IO.userError s!"No module data for {n}")
  unless data.isModule == split && data.constNames.size == data.constants.size do
    throw (IO.userError s!"Unexpected module format for {n}")
  return data

private def exponential : Array Name := #[
  `GI.single_exponential_of_cfsg, `GI.single_exponential_explicit_of_cfsg,
  `GI.single_exponential_run_of_cfsg, `GI.single_exponential_joint_of_cfsg]

private def single : Array Name := #[
  `GI.enumeration_of_cfsg, `GI.enumeration_explicit_of_cfsg,
  `GI.enumeration_run_of_cfsg, `GI.enumeration_joint_of_cfsg]

private def catalogue : Array Name := #[
  `GI.enumeration_of_catalogue, `GI.enumeration_explicit_of_catalogue,
  `GI.enumeration_run_of_catalogue, `GI.enumeration_joint_of_catalogue]

private def quarticSingle : Array Name := #[
  `GI.quartic_of_cfsg, `GI.quartic_explicit_of_cfsg,
  `GI.quartic_run_of_cfsg, `GI.quartic_joint_of_cfsg]

private def quarticCatalogue : Array Name := #[
  `GI.quartic_of_catalogue, `GI.quartic_explicit_of_catalogue,
  `GI.quartic_run_of_catalogue]

-- The reference statements and their premises must also come from the replay.
private def required : Array Name :=
  exponential ++ single ++ catalogue ++ quarticSingle ++ quarticCatalogue ++
  #[`GI.SingleExponentialEvaluator.evaluator_iff, `GI.UniformSingleExponentialGI,
    `GI.EnumerationEvaluator.evaluator_iff, `GI.QuarticEvaluator.evaluator_iff,
    `GI.RAM.Program, `GI.UniformEnumerationGI, `GI.UniformQuarticGI, `GI.CFSG,
    `GI.CFSG.Factors, `GI.CFSG.factors_of_catalogue,
    `GI.Simple.ExceptionalBridge.CatalogSchreier]

private def theoremType (env : Kernel.Environment) (n : Name) : IO Expr := do
  let some (.thmInfo info) := env.find? n | throw (IO.userError s!"Missing theorem {n}")
  unless info.levelParams.isEmpty do throw (IO.userError s!"Unexpected universes on {n}")
  return info.type

-- Strip the same three existentials from the two sides of evaluator_iff.
-- At the conjunction both clauses refer to the same loose indices for b, a, p.
private def shared : List Name → Expr → Expr → IO Expr
  | [], x, y => do
    unless x.isForall && y.isForall do
      throw (IO.userError "Expected the graph inputs immediately after the witnesses")
    for i in [:3] do
      unless x.hasLooseBVar i && y.hasLooseBVar i do
        throw (IO.userError s!"Unused shared witness at index {i}")
    return mkApp2 (mkConst `And) x y
  | ty :: rest, x, y => do
    let .app (.app (.const `Exists us) a) (.lam n b p .default) := x |
      throw (IO.userError "Missing evaluator witness")
    let .app (.app (.const `Exists vs) c) (.lam _ d q .default) := y |
      throw (IO.userError "Missing run witness")
    unless us == vs && a == mkConst ty && b == a && c == a && d == a do
      throw (IO.userError s!"Expected a common witness of type {ty}")
    return mkApp2 (mkConst `Exists us) a (.lam n b (← shared rest p q) .default)

private def checkGoal (env : Kernel.Environment) (n : Name) (premises : Array Expr)
    (expected : Expr) : IO Unit := do
  let mut ty ← theoremType env n
  for premise in premises do
    let .forallE _ actual body .default := ty |
      throw (IO.userError s!"Missing explicit classification argument of {n}")
    unless actual == premise && !body.hasLooseBVars do
      throw (IO.userError s!"Changed or dependent classification argument of {n}")
    ty := body
  unless ty == expected do throw (IO.userError s!"Unexpected conclusion or extra argument of {n}")

private def checkFamily (env : Kernel.Environment) (uniform evaluator : Name)
    (direct viaCatalogue : Array Name) (inputs : Array Expr) (jointCatalogue : Bool) : IO Unit := do
  let .app (.app (.const `Iff []) lhs) rhs ← theoremType env evaluator |
    throw (IO.userError s!"Expected an unconditional equivalence in {evaluator}")
  let joint ← shared [`GI.RAM.Program, `Nat, `Nat] lhs rhs
  let separate := #[mkConst uniform, lhs, rhs]
  let goals := separate.push joint
  let other := if jointCatalogue then goals else separate
  unless direct.size == goals.size && viaCatalogue.size == other.size do
    throw (IO.userError s!"Incomplete endpoint list for {uniform}")
  for n in direct, expected in goals do
    checkGoal env n #[mkConst `GI.CFSG] expected
  for n in viaCatalogue, expected in other do
    checkGoal env n inputs expected

private def checkEndpoints (env : Kernel.Environment) : IO Unit := do
  let .forallE _ a (.forallE _ b (.forallE _ c result .default) .default) .default ←
      theoremType env `GI.CFSG.factors_of_catalogue |
    throw (IO.userError "Expected all three catalogue inputs")
  let some (.defnInfo schreier) := env.find? `GI.Simple.ExceptionalBridge.CatalogSchreier |
    throw (IO.userError "Missing the catalogue form of Schreier")
  unless c == mkConst schreier.name && result == mkConst `GI.CFSG.Factors do
    throw (IO.userError "Changed catalogue reduction")
  let inputs := #[a, b, schreier.value]
  let .app (.app (.const `Iff []) lhs) rhs ←
      theoremType env `GI.SingleExponentialEvaluator.evaluator_iff |
    throw (IO.userError "Missing the single-exponential evaluator")
  let joint ← shared [`GI.RAM.Program, `Nat, `Nat] lhs rhs
  let goals := #[mkConst `GI.UniformSingleExponentialGI, lhs, rhs, joint]
  unless exponential.size == goals.size do
    throw (IO.userError "Incomplete list of single-exponential theorems")
  for n in exponential, expected in goals do
    checkGoal env n #[mkConst `GI.CFSG] expected
  checkFamily env `GI.UniformEnumerationGI `GI.EnumerationEvaluator.evaluator_iff
    single catalogue inputs true
  checkFamily env `GI.UniformQuarticGI `GI.QuarticEvaluator.evaluator_iff
    quarticSingle quarticCatalogue inputs false

-- A generated theorem can occur in multiple modules or in the foundation.
-- Replay each additional body under a fresh name so the kernel cannot reuse it.
private def repeated (old info : ConstantInfo) (fresh : Name) : IO ConstantInfo := do
  let .thmInfo p := info | throw (IO.userError s!"Repeated non-theorem {info.name}")
  let .thmInfo q := old | throw (IO.userError s!"Declaration kind mismatch for {info.name}")
  unless p.levelParams == q.levelParams && p.type == q.type do
    throw (IO.userError s!"Theorem type mismatch for {info.name}")
  if required.contains p.name then
    throw (IO.userError s!"Repeated checked declaration {p.name}")
  return .thmInfo { p with name := fresh }

def run : IO Unit := do
  unless Lean.versionString == "4.36.0" do throw (IO.userError "Expected Lean 4.36.0")
  initSearchPath (← findSysroot)
  let build := (← realPathNormalized ".") / ".lake" / "build" / "lib" / "lean"
  let expected ← inventory
  let mut pending := #[`GIModel, `GITheory, `GIReduce, `GIMachine, `Isomorphism, `GraphIso,
    `TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Presentation,
    `CFSG.Blueprint.Catalog, `CFSG.LieType.Chevalley.RankOneGaussian]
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
    unless expected.contains name do throw (IO.userError s!"Unlisted compact module {name}")
    seen := seen.insert name
    modules := modules + 1
    let data ← readLocal build name
    for imp in data.imports do
      if owned imp.module then
        pending := pending.push imp.module
      else
        unless [`Init, `Lean, `Std, `Mathlib].contains imp.module.getRoot do
          throw (IO.userError s!"Unexpected external import {imp.module} in {name}")
        imports := imports.insert imp.module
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
    unless seen.contains n do throw (IO.userError s!"Unreached compact source module {n}")
  let total := libraries.foldl (fun acc entry => acc + entry.2.2) 0
  unless modules == total do
    throw (IO.userError s!"Expected {total} source modules, reached {modules}")
  let mut foundation : Array Import := #[]
  for n in imports do foundation := foundation.push { module := n }
  let base ← importModules foundation {}
  for n in base.header.moduleNames do
    if owned n then throw (IO.userError s!"Compact module in the foundation: {n}")
  let kernel := base.toKernelEnv
  for (n, info) in decls do
    let some old := kernel.find? n | continue
    let fresh := Name.str n "checkedAgain"
    if (kernel.find? fresh).isSome || decls.contains fresh then
      throw (IO.userError s!"Name collision for {fresh}")
    decls := (decls.erase n).insert fresh (← repeated old info fresh)
    aliases := aliases + 1
  for n in required do
    unless decls.contains n do throw (IO.userError s!"Missing compact declaration {n}")
  IO.println s!"Fresh foundation of {base.header.moduleNames.size} external modules."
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
  checkEndpoints checked
  IO.println s!"Verified {verified} declarations, including all {bodies} theorem bodies."
  IO.println s!"Standard replay omitted {omitted} unsafe or partial non-theorems."
  IO.println "Checked four single-exponential theorems under GI.CFSG."
  IO.println "The joint conclusion binds a common program and both exponents."
  IO.println "Checked four enumeration theorems under GI.CFSG and four under the catalogue inputs."
  IO.println "In each joint enumeration conclusion both clauses use the same program and exponents."
  IO.println "Checked four quartic theorems under GI.CFSG and three under the catalogue inputs."

end CompactReplay

def main : IO Unit := CompactReplay.run
