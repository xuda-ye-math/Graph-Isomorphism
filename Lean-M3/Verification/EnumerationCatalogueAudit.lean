import Isomorphism.Enumeration.Catalogue
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-!
# Check the catalogue route without any change of the computational problem

The three explicit arguments are checked against an independent spelling of
the inputs in `BlueprintAudit`. The remaining conclusions agree literally
with the two sides of the classification-free evaluator equivalence.
-/

open Lean

namespace GI.Verification.Catalogue

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let some equiv := env.find? `GI.EnumerationEvaluator.evaluator_iff |
    throwError "Missing the unconditional evaluator equivalence"
  unless equiv.type.isAppOfArity `Iff 2 do throwError "Expected two equivalent cost statements"
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let targets := #[`GI.enumeration_of_catalogue, `GI.enumeration_explicit_of_catalogue,
    `GI.enumeration_run_of_catalogue]
  let mut sig : Array Expr := #[]
  for target in targets, expected in #[mkConst `GI.UniformEnumerationGI,
      equiv.type.getAppArgs[0]!, equiv.type.getAppArgs[1]!] do
    let some (.thmInfo info) := env.find? target | throwError "Missing theorem {target}"
    unless info.levelParams.isEmpty do throwError "Unexpected universe parameter in {target}"
    let mut result := info.type
    for i in [:3] do
      let .forallE _ arg rest .default := result | throwError "Expected three explicit inputs"
      if target == targets[0]! then
        sig := sig.push arg
      else unless sig[i]! == arg do throwError "Different classification premises on {target}"
      result := rest
    unless result == expected do throwError "Extra inputs or changed conclusion on {target}"
    for ax in ← collectAxioms target do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {target}"
  let some (.thmInfo proof) := env.find? `GI.enumeration_of_catalogue |
    throwError "Missing catalogue reduction"
  let deps := proof.value.getUsedConstantsAsSet
  for n in [`GI.enumeration_of_factors, `GI.CFSG.factors_of_catalogue] do
    unless deps.contains n do throwError "Missing direct dependency {n}"
  logInfo "The three catalogue results lead to the normalized bound and to the same evaluator."

open _root_.CFSG.Blueprint

example : (∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T], Catalog T) →
    (∀ s : TauCeti.SporadicName, Nonempty (NativeSporadic.Carrier s ≃* s.Group)) →
    (∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T],
      (∃ x y : T, x * y ≠ y * x) → Catalog T → Group.IsSolvable (MulAut T ⧸ Simple.inner T)) →
    UniformEnumerationGI := GI.enumeration_of_catalogue

#print axioms GI.enumeration_explicit_of_catalogue
#print axioms GI.enumeration_run_of_catalogue

end GI.Verification.Catalogue
