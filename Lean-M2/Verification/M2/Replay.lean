import Lean.CoreM
import Lean.Replay
import Lean.Util.Sorry

/-!
# Kernel replay of the compact graph isomorphism libraries

Run from the compact project after building all eight libraries. Read their
full declaration tables, including private proof bodies. Only the supporting
Lean and Mathlib modules and their dependencies enter the initial environment.
The two classification routes remain conditional after replay.
-/

set_option autoImplicit false

open Lean

namespace CompactReplay

private def libraries : Array (Name × System.FilePath × Nat) := #[
  (`GIModel, ".", 14), (`GITheory, ".", 1998), (`GIReduce, ".", 2995),
  (`GIMachine, ".", 1425), (`Isomorphism, ".", 2572),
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

private def single : Array Name := #[`GI.quartic_of_cfsg, `GI.quartic_explicit_of_cfsg,
  `GI.quartic_run_of_cfsg, `GI.quartic_joint_of_cfsg]

private def catalogue : Array Name := #[`GI.quartic_of_catalogue, `GI.quartic_explicit_of_catalogue,
  `GI.quartic_run_of_catalogue]

private def theoremType (env : Kernel.Environment) (n : Name) : IO Expr := do
  let some (.thmInfo info) := env.find? n | throw (IO.userError s!"Missing theorem {n}")
  unless info.levelParams.isEmpty do throw (IO.userError s!"Unexpected universes on {n}")
  return info.type

-- Join the two evaluator clauses under exactly the same program and exponents.
private def shared : Nat → Expr → Expr → IO Expr
  | 0, x, y => pure (mkApp2 (mkConst `And) x y)
  | k+1, x, y => do
    let .app (.app (.const `Exists us) a) (.lam n b p .default) := x |
      throw (IO.userError "Missing evaluator witness")
    let .app (.app (.const `Exists vs) c) (.lam _ d q .default) := y |
      throw (IO.userError "Missing run witness")
    unless us == vs && a == c && b == d do throw (IO.userError "Witness types differ")
    return mkApp2 (mkConst `Exists us) a (.lam n b (← shared k p q) .default)

private def checkEndpoints (env : Kernel.Environment) : IO Unit := do
  let .app (.app (.const `Iff []) lhs) rhs ← theoremType env `GI.QuarticEvaluator.evaluator_iff |
    throw (IO.userError "Expected both evaluator statements")
  let goals := #[mkConst `GI.UniformQuarticGI, lhs, rhs]
  for n in single, expected in goals.push (← shared 3 lhs rhs) do
    let .forallE _ h result .default ← theoremType env n |
      throw (IO.userError s!"Missing classification argument of {n}")
    unless h == mkConst `GI.CFSG && result == expected do
      throw (IO.userError s!"Unexpected type of {n}")
  let .forallE _ a (.forallE _ b (.forallE _ c result .default) .default) .default ←
      theoremType env `GI.CFSG.factors_of_catalogue |
    throw (IO.userError "Expected all three catalogue inputs")
  let some (.defnInfo schreier) := env.find? `GI.Simple.ExceptionalBridge.CatalogSchreier |
    throw (IO.userError "Missing the catalogue form of Schreier")
  unless c == mkConst schreier.name && result == mkConst `GI.CFSG.Factors do
    throw (IO.userError "Changed catalogue reduction")
  for n in catalogue, expected in goals do
    let mut ty ← theoremType env n
    for premise in #[a, b, schreier.value] do
      let .forallE _ actual body .default := ty |
        throw (IO.userError s!"Missing catalogue argument of {n}")
      unless actual == premise do throw (IO.userError s!"Changed catalogue input of {n}")
      ty := body
    unless ty == expected do throw (IO.userError s!"Unexpected conclusion of {n}")

-- A generated theorem can occur in multiple modules or in the foundation.
-- Replay each additional body under a fresh name so the kernel cannot reuse it.
private def repeated (old info : ConstantInfo) (fresh : Name) : IO ConstantInfo := do
  let .thmInfo p := info | throw (IO.userError s!"Repeated non-theorem {info.name}")
  let .thmInfo q := old | throw (IO.userError s!"Declaration kind mismatch for {info.name}")
  unless p.levelParams == q.levelParams && p.type == q.type do
    throw (IO.userError s!"Theorem type mismatch for {info.name}")
  if single.contains p.name || catalogue.contains p.name then
    throw (IO.userError s!"Repeated endpoint {p.name}")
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
  unless modules == 9353 do throw (IO.userError s!"Unexpected module count {modules}")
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
  for n in single ++ catalogue do
    unless decls.contains n do throw (IO.userError s!"Missing compact endpoint {n}")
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
  IO.println "Checked four quartic theorems under GI.CFSG and three under the catalogue inputs."

end CompactReplay

def main : IO Unit := CompactReplay.run
