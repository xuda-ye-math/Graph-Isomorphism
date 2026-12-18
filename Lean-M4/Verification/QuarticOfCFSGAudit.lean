import Isomorphism.Quartic.OfCFSG
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-!
# Conditional quartic theorem on literal presentations

Expand the input, answer and bit charge independently of the package
predicates. The only premise on the algorithm theorem is the local
classification statement expanded in CFSGAudit.lean. An axiom check
alone would not detect an extra theorem argument.
-/

namespace GI.Verification.QuarticOfCFSG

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
              2 ^ (a * d ^ 4) * (n + 2) ^ b := by
  obtain ⟨p, a, b, run⟩ := quartic_explicit_of_cfsg h
  refine ⟨p, a, b, ?_⟩
  intro n d G H r s hG hH hr hs
  obtain ⟨ans, ok, cost⟩ := answers_iff.mp (run n d G H _ hG hH ⟨r, s, hr, hs, rfl⟩)
  refine ⟨ans, ?_, cost⟩
  cases ans <;> exact ok

open Lean

run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for target in [`GI.quartic_of_factors, `GI.quartic_of_cfsg, `GI.quartic_explicit_of_cfsg,
      `GI.Verification.QuarticOfCFSG.explicit, `GI.quartic_factor,
      `GI.UniformQuarticGI.normalized] do
    for ax in ← collectAxioms target do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {target}"
  let some (.thmInfo core) := env.find? `GI.quartic_of_factors |
    throwError "Missing internal quartic theorem"
  let .forallE _ factors result .default := core.type |
    throwError "Expected an explicit simple-factor argument"
  unless core.levelParams.isEmpty && factors == mkConst `GI.CFSG.Factors &&
      result == mkConst `GI.UniformQuarticGI do
    throwError "Unexpected internal quartic theorem signature"
  for target in [`GI.quartic_of_cfsg, `GI.quartic_explicit_of_cfsg,
      `GI.Verification.QuarticOfCFSG.explicit] do
    let some (.thmInfo info) := env.find? target | throwError "Missing theorem {target}"
    let .forallE _ hyp out .default := info.type | throwError "Missing argument to {target}"
    unless info.levelParams.isEmpty && hyp == mkConst `GI.CFSG do
      throwError "Expected exactly the classification premise in {target}"
    if target == `GI.quartic_of_cfsg then
      unless out == mkConst `GI.UniformQuarticGI do throwError "Wrong target in {target}"
    else
      unless out.isAppOf `Exists do throwError "Expected program existence in {target}"
    logInfo m!"Checked the explicit CFSG premise and the result of {target}."

-- Distinguish the installed proof from the earlier reductions. Inspect
-- local types and bodies, including definitions outside the GI namespace.
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let libs := [`GIModel, `GITheory, `GIReduce, `GIMachine, `Isomorphism]
  let forbidden := [`GI.Simple.ExplicitClassification, `GI.Simple.OuterSolvable,
    `GI.CFSG.aut_of_le, `GI.CFSG.remaining_of_le,
    `GI.CFSG.Factors.aut_of_le, `GI.CFSG.Factors.remaining_of_le]
  let target := `GI.quartic_explicit_of_cfsg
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
  for dep in [`GI.CFSG, `GI.CFSG.factors, `GI.CFSG.Factors, `GI.quartic_of_factors,
      `GI.quartic_of_cfsg, `GI.UniformQuarticGI.normalized,
      `GI.Quartic.Model.Reduced.Installed.installed_window,
      `GI.enumeration_of_factors, `GI.UniformEnumerationGI.quartic] do
    unless seen.contains dep do throwError "Missing dependency {dep} in {target}"
  logInfo m!"Checked {count} project-local dependencies of {target}."

#print axioms GI.quartic_explicit_of_cfsg
#print axioms GI.Verification.QuarticOfCFSG.explicit

end GI.Verification.QuarticOfCFSG
