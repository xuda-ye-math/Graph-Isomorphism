import Isomorphism.Enumeration.OfCFSG
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-!
# Conditional enumeration theorem on literal presentations

Expand the input, answer and bit charge independently of the package
predicates. The only premise on the algorithm theorem is the local
classification statement expanded in CFSGAudit.lean. An axiom check
alone would not detect an extra theorem argument.
-/

namespace GI.Verification.EnumerationOfCFSG

theorem explicit (h : GI.CFSG) :
    ∃ (p : RAM.Program) (a b : ℕ),
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (r s : Fin n → List (Fin n)),
        (∀ v, (G.neighborSet v).ncard ≤ d) →
        (∀ v, (H.neighborSet v).ncard ≤ d) →
        (∀ i, (r i).Nodup ∧ ∀ j, j ∈ r i ↔ G.Adj i j) →
        (∀ i, (s i).Nodup ∧ ∀ j, j ∈ s i ↔ H.Adj i j) →
        ∃ (ans : Option (Equiv.Perm (Fin n))),
          (match ans with
           | none => ¬ Nonempty (G ≃g H)
           | some σ => ∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j)) ∧
          ∃ (t : ℕ) (w : RAM.State),
            RAM.Halts ⟨[p], RAM.State.initial (encodeInput r s)⟩ t w ∧
            w.reg 1 = (Codec.answer n).put ans ∧
            (encodeInput r s).length + t + ((Codec.answer n).put ans).length ≤
              2 ^ (a * (d * Nat.clog 2 (d + 2))) * (n + 2) ^ b := by
  obtain ⟨p, a, b, run⟩ := enumeration_explicit_of_cfsg h
  refine ⟨p, a, b, ?_⟩
  intro n d G H r s hG hH hr hs
  obtain ⟨ans, ok, cost⟩ := answers_iff.mp (run n d G H _ hG hH ⟨r, s, hr, hs, rfl⟩)
  refine ⟨ans, ?_, cost⟩
  cases ans <;> exact ok

open Lean

run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for target in [`GI.enumeration_of_factors, `GI.enumeration_of_cfsg, `GI.enumeration_explicit_of_cfsg,
      `GI.Verification.EnumerationOfCFSG.explicit, `GI.enumeration_factor,
      `GI.UniformEnumerationGI.normalized] do
    for ax in ← collectAxioms target do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {target}"
  let some (.thmInfo core) := env.find? `GI.enumeration_of_factors |
    throwError "Missing internal enumeration theorem"
  let .forallE _ factors result .default := core.type |
    throwError "Expected an explicit simple-factor argument"
  unless core.levelParams.isEmpty && factors == mkConst `GI.CFSG.Factors &&
      result == mkConst `GI.UniformEnumerationGI do
    throwError "Unexpected internal enumeration theorem signature"
  for target in [`GI.enumeration_of_cfsg, `GI.enumeration_explicit_of_cfsg,
      `GI.Verification.EnumerationOfCFSG.explicit] do
    let some (.thmInfo info) := env.find? target | throwError "Missing theorem {target}"
    let .forallE _ hyp out .default := info.type | throwError "Missing argument to {target}"
    unless info.levelParams.isEmpty && hyp == mkConst `GI.CFSG do
      throwError "Expected exactly the classification premise in {target}"
    if target == `GI.enumeration_of_cfsg then
      unless out == mkConst `GI.UniformEnumerationGI do throwError "Wrong target in {target}"
    else
      unless out.isAppOf `Exists do throwError "Expected program existence in {target}"
    logInfo m!"Checked the explicit CFSG premise and the result of {target}."

-- Distinguish the installed proof from the earlier reductions. Inspect
-- local types and bodies, including definitions outside the GI namespace.
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let libs := [`GIModel, `GITheory, `GIReduce, `GIMachine, `Isomorphism]
  let forbidden := [`GI.QuarticBudget, `GI.UniformQuarticGI,
    `GI.Simple.ExplicitClassification, `GI.Simple.OuterSolvable,
    `GI.CFSG.aut_of_le, `GI.CFSG.remaining_of_le,
    `GI.CFSG.Factors.aut_of_le, `GI.CFSG.Factors.remaining_of_le]
  let target := `GI.enumeration_explicit_of_cfsg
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
  for dep in [`GI.CFSG, `GI.CFSG.factors, `GI.CFSG.Factors, `GI.enumeration_of_factors,
      `GI.enumeration_of_cfsg, `GI.UniformEnumerationGI.normalized,
      `GI.Enumeration.of_fixed,
      `GI.Enumeration.of_chief_formulas,
      `GI.Vector.Affine.Frame.Chief.mixedCells,
      `GI.Quartic.TableRAM.Lifted.computes,
      `GI.RAM.First.Quartic.Inflation.Affine.Terminal.fixed_visible,
      `GI.RAM.First.Quartic.Inflation.Affine.Terminal.labels_visible,
      `GI.Quartic.Model.Reduced.Installed.enumeration_of_execution,
      `GI.Enumeration.Table.uniform_of_fixed,
      `GI.Enumeration.tree_cost,
      `GI.RAM.EnumerationWindow.direct_run,
      `GI.Enumeration.request_le_work,
      `GI.Vector.Affine.Frame.Chief.sourced_weight,
      `GI.Faithful.Ordinary.Elementary.Completion.Ticket.active_weight,
      `GI.Vector.Affine.Job.Seed.enumeration_row,
      `GI.Vector.Affine.Orbit.visits_unique,
      `GI.Vector.Homogeneous.Terminal.Nonprincipal.Enumeration.cell_priced,
      `GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal.Direct.enumerationSolve,
      `GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers.jointColumns,
      `GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers.chosenWidth,
      `GI.RAM.First.Quartic.Inflation.Affine.Terminal.Shown.restoreVisible] do
    unless seen.contains dep do throwError "Missing dependency {dep} in {target}"
  logInfo m!"Checked {count} project-local dependencies of {target}."

#print axioms GI.enumeration_explicit_of_cfsg
#print axioms GI.Verification.EnumerationOfCFSG.explicit

end GI.Verification.EnumerationOfCFSG
