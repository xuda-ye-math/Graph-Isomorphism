module

import all Equivalence.Main
import all Equivalence.Classification
import all Equivalence.Families
import all Equivalence.Coverage
import Lean

/-!
# Supplemental audit

Check the exact local proposition, the graph program and its two time
accounts. Check also which constants the bridge actually invokes. The
ordinary graph build keeps its own explicit classification parameter.
-/

set_option autoImplicit false

open GI GI.Equivalence

#check GI.Equivalence.of_classification
#check GI.Equivalence.axiomMath
#check GI.Equivalence.classification
#check GI.Equivalence.graph_isomorphism
#print GI.CFSG
#print GI.LogSquared.Advertised
#print GI.Verification.GlobalAudit.Literal

example : GI.CFSG := GI.Equivalence.classification

example : GI.UniformLogSquaredFullGI := by
  obtain ⟨p, a, b, hp, _⟩ := GI.Equivalence.graph_isomorphism
  exact ⟨p, a, b, hp⟩

open Lean in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  let checks : List (Name × List Name) := [
    (``GI.Equivalence.catalog,
      [`CFSG.RankThree.PartOne.TCB.catalogBridgeFor_all]),
    (``GI.Equivalence.exceptional,
      [``GI.Equivalence.split, ``GI.Equivalence.twisted, ``GI.Equivalence.suzuki,
       ``GI.Equivalence.Ree.small, ``GI.Equivalence.Ree.large, ``GI.Equivalence.Ree.tits]),
    (``GI.Equivalence.listed_of_catalog,
      [``GI.Equivalence.classical, ``GI.Equivalence.exceptional, ``GI.Equivalence.sporadic]),
    (``GI.Equivalence.of_classification,
      [``GI.Equivalence.catalog, ``GI.Equivalence.listed_of_catalog]),
    (``GI.Equivalence.axiomMath,
      [`CFSG.Certified.classification_finite_simple_groups]),
    (``GI.Equivalence.classification,
      [``GI.Equivalence.of_classification, ``GI.Equivalence.axiomMath]),
    (``GI.Equivalence.graph_isomorphism,
      [``GI.Equivalence.classification, ``GI.log_squared_full_joint_of_cfsg,
       ``GI.Verification.GlobalAudit.literal_iff, ``GI.LogSquared.Recount.squared])]
  for (root, required) in checks do
    let some (.thmInfo info) := env.find? root
      | throwError "Expected a theorem at {root}"
    let used := info.value.getUsedConstants
    for dep in required do
      unless used.contains dep do
        throwError "Missing direct proof dependency {root} -> {dep}"
      logInfo m!"Proof dependency {root} -> {dep}"
    let axs ← collectAxioms root
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {root}"
    logInfo m!"{root} depends on axioms {axs.toList}"
  logInfo m!"Classification and graph audit passed for {checks.length} theorems."
