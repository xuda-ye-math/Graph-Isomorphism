import Isomorphism.SingleExponential.OfCFSG
import Lean

/-!
# Dependencies of the joint statement in isolation

Walk from just the single-exponential theorem. Other endpoints, recorded
audits and declarations linked by the outline are not additional roots.
-/

open Lean

namespace GI.Verification.SingleExponentialRoute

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

/-- Traverse implementation dependencies inside the project. Imports
from Lean and Mathlib cannot point back into the local libraries. -/
private def requireUses (env : Environment) (start : Name) (targets : List Name) :
    Elab.Command.CommandElabM Unit := do
  if targets.isEmpty then return
  let mut needed := targets
  let mut pending := #[start]
  let mut seen : Std.HashSet Name := {}
  while !pending.isEmpty && !needed.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    if needed.contains n then needed := needed.erase n
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless [`GIModel, `GITheory, `GIReduce, `GIMachine, `Isomorphism].contains mod.getRoot do
      continue
    let some c := env.find? n | throwError "Missing declaration {n}"
    for dep in proofEdges c do
      if !seen.contains dep then pending := pending.push dep
  unless needed.isEmpty do throwError "No proof path from {start} to {needed}"

/-- Except for a supplied factor premise, an arrow records occurrence
in the dependency closure of the named declaration. The factor proof
is passed at final assembly. Each generic consumer must take exactly
the proposition produced by that proof as an explicit argument. -/
private def takesFactors : Expr → Bool
  | .forallE _ ty rest binder =>
    (binder == .default && ty == mkConst `GI.CFSG.Factors) || takesFactors rest
  | _ => false

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let root := `GI.single_exponential_joint_of_cfsg
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut pending := #[root]
  let mut seen : Std.HashSet Name := {}
  let mut modules : Std.HashSet Name := {}
  let mut thms : Nat := 0
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throwError "Missing dependency {n}"
    if c.isUnsafe || c.isPartial then throwError "Unsafe or partial dependency {n}"
    if let .axiomInfo _ := c then
      unless allowed.contains n do throwError "Unexpected axiom {n}"
      logInfo m!"Logical axiom {n}"
    if let .thmInfo _ := c then thms := thms + 1
    if let some idx := env.getModuleIdxFor? n then
      modules := modules.insert env.header.moduleNames[idx.toNat]!
    for dep in proofEdges c do
      if !seen.contains dep then pending := pending.push dep
  logInfo m!"One root reaches {seen.size} declarations, including {thms} theorems in a total of {modules.size} modules."
  for n in [`GI.Simple.ExplicitClassification, `GI.CFSG.factors_of_catalogue,
      `GI.enumeration_of_cfsg, `GI.enumeration_joint_of_cfsg,
      `GI.quartic_of_cfsg, `GI.quartic_joint_of_cfsg] do
    if seen.contains n then throwError "Unexpected dependency on {n}"
  let some (.thmInfo supply) := env.find? `GI.CFSG.factors | throwError "Missing factor proof"
  let .forallE _ premise result .default := supply.type | throwError "Missing hypothesis"
  unless premise == mkConst `GI.CFSG && result == mkConst `GI.CFSG.Factors do
    throwError "Changed factor supplier"
  let rows ← IO.FS.readFile "Verification/explorer/current.tsv"
  let mut index : Std.HashMap String Name := {}
  let mut paths : Nat := 0
  let mut uses : Nat := 0
  for row in (rows.splitOn "\n").drop 1 do
    if row.isEmpty then continue
    let fields := (row.splitOn "\t").toArray
    unless fields.size == 9 do throwError "Unexpected proof map row"
    let key := fields[0]!
    let target := fields[6]!.toName
    unless seen.contains target do throwError "The joint theorem does not reach {target}"
    if index.contains key then throwError "Duplicate step {key}"
    let some c := env.find? target | throwError "Missing declaration {target}"
    let mut needed := []
    for parent in fields[3]!.splitOn "," do
      if parent.isEmpty then continue
      let some origin := index[parent]? | throwError "Unknown or unordered prerequisite {parent}"
      if origin == `GI.CFSG.factors && takesFactors c.type then
        uses := uses + 1
        logInfo m!"The factor proof supplies an explicit argument to {target}."
      else
        needed := origin :: needed
        paths := paths + 1
    requireUses env target needed
    index := index.insert key target
  unless index["Main"]? == some root && index["Factors"]? == some `GI.CFSG.factors do
    throwError "Changed graph or factor theorem"
  logInfo m!"Checked {index.size} anchors from the joint theorem alone, {paths} dependency paths and {uses} factor applications."

end GI.Verification.SingleExponentialRoute
