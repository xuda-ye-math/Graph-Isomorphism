import Lean
import GIModel
import GITheory
import GIReduce
import GIMachine
import Isomorphism

/-!
# Check the axiom closure of every theorem in the five project libraries

The declarations are selected by originating module, including private
lemmas, generated proof obligations and theorems outside namespace GI.
Explicit parameters are inspected separately in the milestone audits.
-/

open Lean

run_cmd do
  let env ← getEnv
  let roots := [`GIModel, `GITheory, `GIReduce, `GIMachine, `Isomorphism]
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut proofs : Nat := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    unless roots.any (fun r => r.isPrefixOf name) do continue
    modules := modules + 1
    for n in data.constNames do
      let some info := env.find? n | throwError "Missing declaration {n} in {name}"
      match info with
      | .axiomInfo _ => throwError "Project axiom in {name}: {n}"
      | .thmInfo _ =>
        proofs := proofs + 1
        for ax in ← collectAxioms n do
          unless allowed.contains ax do
            throwError "Disallowed axiom {ax} in {name}, theorem {n}"
      | _ => pure ()
  unless (modules > roots.length ∧ proofs > 0) do
    throwError "Unexpectedly empty audit"
  logInfo m!"Audited {proofs} theorem declarations across {modules} project modules (including roots)."
