import Isomorphism.Enumeration.OfCFSG
import Isomorphism.Enumeration.Evaluator
import Lean.Util.CollectAxioms

namespace GI.Verification.EnumerationEvaluator

open GI.EnumerationEvaluator

/-- The installed implication has one explicit classification premise. -/
theorem evaluator_of_cfsg (h : GI.CFSG) :
    ∃ (p : RAM.Program) (a b : ℕ),
      ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (r s : Fin n → List (Fin n)),
        (∀ i, (r i).Nodup ∧ ∀ j, j ∈ r i ↔ G.Adj i j) →
        (∀ i, (s i).Nodup ∧ ∀ j, j ∈ s i ↔ H.Adj i j) →
        let w := wire r s
        let d := max (Finset.univ.sup fun i => (r i).length) (Finset.univ.sup fun i => (s i).length)
        let limit := 2 ^ (a * (d * Nat.clog 2 (d + 2))) * (n + 2) ^ b
        ∃ c final, RAM.run limit ⟨[p], ⟨fun i => if i = 0 then w else [], fun _ => false⟩⟩ =
            some (c, final) ∧
          w.length + c + (final.reg 1).length ≤ limit ∧
          ((final.reg 1 = [false] ∧ ∀ σ : Equiv.Perm (Fin n),
              ¬ (∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j))) ∨
            ∃ σ : Equiv.Perm (Fin n), final.reg 1 = true :: labels (List.ofFn σ) ∧
              ∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j)) :=
  evaluator_iff.mp (GI.enumeration_explicit_of_cfsg h)

open Lean

run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for target in [`GI.EnumerationEvaluator.pointwise_iff,
      `GI.EnumerationEvaluator.evaluator_iff,
      `GI.Verification.EnumerationEvaluator.evaluator_of_cfsg,
      `GI.enumeration_explicit_of_cfsg, `GI.enumeration_run_of_cfsg] do
    let some (.thmInfo info) := env.find? target | throwError "Missing theorem {target}"
    unless info.levelParams.isEmpty do throwError "Unexpected universes in {target}"
    for ax in ← collectAxioms target do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {target}"
  let some equiv := env.find? `GI.EnumerationEvaluator.evaluator_iff |
    throwError "Missing the evaluator equivalence"
  unless equiv.type.isAppOfArity `Iff 2 do throwError "Expected an unconditional equivalence"
  for (target, arg) in [(`GI.enumeration_explicit_of_cfsg, 0),
      (`GI.enumeration_run_of_cfsg, 1), (`GI.Verification.EnumerationEvaluator.evaluator_of_cfsg, 1)] do
    let some info := env.find? target | throwError "Missing {target}"
    let .forallE _ premise conclusion .default := info.type | throwError "Expected a premise"
    unless premise == mkConst `GI.CFSG && conclusion.isAppOf `Exists &&
        conclusion == equiv.type.getAppArgs[arg]! do
      throwError "Expected the exact quantified claim after the single CFSG premise in {target}"
  logInfo "Verified the two sides of the enumeration evaluator equivalence."

#print axioms pointwise_iff
#print axioms evaluator_iff
#print axioms GI.enumeration_run_of_cfsg
#print axioms evaluator_of_cfsg

end GI.Verification.EnumerationEvaluator

