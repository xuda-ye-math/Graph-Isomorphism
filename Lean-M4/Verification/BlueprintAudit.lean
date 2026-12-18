import GITheory.FPT.Blueprint
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-!
# Verification of the blueprint reduction

The conclusion uses local simple-factor estimates. The expanded
arguments below give the precise quotient by inner automorphisms
used by Schreier. The two homomorphisms into fixed matrix groups
are checked dependencies of the proof.
-/

namespace GI.Verification.BlueprintAudit

open GI.Simple
open _root_.CFSG.Blueprint

example :
    (∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T], Catalog T) →
    (∀ s : TauCeti.SporadicName, Nonempty (NativeSporadic.Carrier s ≃* s.Group)) →
    (∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T],
      (∃ a b : T, a * b ≠ b * a) → Catalog T → Group.IsSolvable (MulAut T ⧸ inner T)) →
    GI.CFSG.Factors := GI.CFSG.factors_of_catalogue

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let target := `GI.CFSG.factors_of_catalogue
  let some (.thmInfo proof) := env.find? target | throwError "Missing theorem {target}"
  unless proof.levelParams.isEmpty do throwError "Unexpected universe parameters on {target}"
  let mut result := proof.type
  for _ in [:3] do
    let .forallE _ _ rest .default := result | throwError "Expected three explicit inputs"
    result := rest
  unless result == mkConst `GI.CFSG.Factors do throwError "Unexpected result or extra argument"
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for ax in ← collectAxioms target do
    unless allowed.contains ax do throwError "Unexpected axiom {ax} in {target}"
  let forbidden := [`GI.CFSG, `GI.Simple.ExplicitClassification, `GI.Simple.OuterSolvable,
    `CFSG.Open.ordRee, `CFSG.Open.ordTwistedF4, `CFSG.Open.ordTits]
  let mut pending := #[target]
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    if forbidden.contains n then throwError "Unexpected input {n}"
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless (`GITheory).isPrefixOf m do continue
    let some info := env.find? n | throwError "Missing declaration {n}"
    for dep in info.getUsedConstantsAsSet do
      if !seen.contains dep then pending := pending.push dep
  for n in [`CFSG.Blueprint.Catalog, `CFSG.Blueprint.ReeTitsModel,
      `CFSG.Blueprint.ChevalleyExceptionalModel, `CFSG.Blueprint.NativeSporadic.Carrier,
      `GI.Simple.ExceptionalBridge.CatalogSchreier,
      `GI.Simple.ExceptionalBridge.smallReeRoot, `GI.Simple.ExceptionalBridge.largeReeRoot, `GI.Simple.SmallBridge.no_cyclic,
      `GI.Simple.SmallBridge.of_alternating, `GI.Simple.ClassicalBridge.of_classicalRep,
      `GI.Simple.SuzukiBridge.coverage, `GI.Simple.ExceptionalBridge.low_of_reeTits,
      `GI.Height.OuterBudget.Low.of_solvable, `GI.Simple.GeckBridge.of_chevalley,
      `GI.Simple.GeckBridge.equiv, `GI.Simple.GeckBridge.diagram, `GI.Simple.GeckBridge.intertwine,
      `GI.Simple.ExceptionalBridge.reeTits_of_roots, `GI.Simple.ExceptionalBridge.linear_through_derived,
      `GI.Simple.ExceptionalBridge.adjoint_dimension_order, `GI.Simple.ExceptionalBridge.g2_size,
      `GI.Simple.ExceptionalBridge.f4_size] do
    unless seen.contains n do throwError "Missing dependency {n}"
  logInfo "Checked three explicit inputs to the blueprint reduction and the local comparisons."

#print axioms GI.CFSG.factors_of_catalogue

end GI.Verification.BlueprintAudit
