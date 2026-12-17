import Lean
import GraphIso.Wielandt.Final
import GraphIso.TM.Main

/-!
# Check every theorem in the selected GraphIso dependency

The check covers the source modules that actually enter the string
solver and the stack compiler. Upstream examples, comparator stubs
and the one-tape conversion lie outside these imports.
-/

open Lean

run_cmd do
  let env ← getEnv
  let allowed := [`propext,`Classical.choice,`Quot.sound]
  let mut modules : Nat := 0
  let mut proofs : Nat := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    unless (`GraphIso).isPrefixOf name do continue
    modules := modules + 1
    for n in data.constNames do
      let some info := env.find? n | throwError "Missing declaration {n} in {name}"
      match info with
      | .axiomInfo _ => throwError "Imported axiom in {name}: {n}"
      | .thmInfo _ =>
        proofs := proofs + 1
        for ax in ← collectAxioms n do
          unless allowed.contains ax do
            throwError "Disallowed axiom {ax} in {name}, theorem {n}"
      | _ => pure ()
  unless modules == 299 && proofs > 0 do throwError "Unexpected selection of {modules} modules"
  logInfo m!"Audited {proofs} theorem declarations in {modules} imported GraphIso modules."

#print axioms GraphIso.Wielandt.mainSolve_final
#print axioms GraphIso.TM.main_tm
