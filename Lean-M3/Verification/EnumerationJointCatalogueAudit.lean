import Isomorphism.Enumeration.Catalogue
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-!
# One program and two exponents for both formulations

The library proves the joint result under one explicit GI.CFSG premise.
Here we prove it again from the three catalogue hypotheses. Each proof
chooses one triple before either specification quantifies over inputs.

The program reads only the encoded graph pair. The first clause works for
every common degree bound. The second uses the largest row length and
charges the input, the exact transition cost and the output together.
Fuel bounds the interpreter's steps and is invisible to the program.
-/

set_option autoImplicit false

namespace GI.Verification

open _root_.CFSG.Blueprint GI.EnumerationEvaluator

theorem enumeration_joint_of_catalogue
    (exhaustive : ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T], Catalog T)
    (sporadic : ∀ s : TauCeti.SporadicName, Nonempty (NativeSporadic.Carrier s ≃* s.Group))
    (schreier : ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T],
      (∃ x y : T, x * y ≠ y * x) → Catalog T → Group.IsSolvable (MulAut T ⧸ Simple.inner T)) :
    ∃ (p : RAM.Program) (a b : ℕ),
      (∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        Answers p G H input (2 ^ (a * (d * Nat.clog 2 (d + 2))) * (n + 2) ^ b)) ∧
      (∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (r s : Fin n → List (Fin n)),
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
              ∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j))) :=
  (enumeration_explicit_of_catalogue exhaustive sporadic schreier).elim fun p ha =>
    ha.elim fun a hb => hb.elim fun b h =>
      ⟨p, a, b, h, (pointwise_iff p a b).mp h⟩

end GI.Verification

-- Compare the clauses with the installed theorems under the same binders.
-- Expression equality allows different names for the bound variables.
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let some (.thmInfo equiv) := env.find? `GI.EnumerationEvaluator.evaluator_iff |
    throwError "Missing evaluator equivalence"
  let .app (.app (.const `Iff []) answers) runs := equiv.type |
    throwError "Expected an unconditional evaluator equivalence"
  for (name, normalized, execution, count) in
      [(`GI.enumeration_joint_of_cfsg, `GI.enumeration_explicit_of_cfsg, `GI.enumeration_run_of_cfsg, 1),
       (`GI.enumeration_joint_of_catalogue, `GI.enumeration_explicit_of_catalogue,
        `GI.enumeration_run_of_catalogue, 3),
       (`GI.Verification.enumeration_joint_of_catalogue, `GI.enumeration_explicit_of_catalogue,
        `GI.enumeration_run_of_catalogue, 3)] do
    let some (.thmInfo joint) := env.find? name | throwError "Missing theorem {name}"
    unless joint.levelParams.isEmpty do throwError "Unexpected universe parameters on {name}"
    for (source, expected) in [(normalized, answers), (execution, runs)] do
      let some (.thmInfo original) := env.find? source | throwError "Missing theorem {source}"
      unless original.levelParams.isEmpty do throwError "Unexpected universe parameters on {source}"
      let mut x := joint.type
      let mut y := original.type
      for _ in [:count] do
        let .forallE _ a p .default := x | throwError "Expected an explicit premise of {name}"
        let .forallE _ b q .default := y | throwError "Expected an explicit premise of {source}"
        unless a == b && !p.hasLooseBVars && !q.hasLooseBVars do
          throwError "Changed or dependent group hypothesis in {name}"
        if count == 1 && a != mkConst `GI.CFSG then throwError "Expected GI.CFSG"
        x := p
        y := q
      unless y == expected do throwError "Unexpected binder or conclusion in {source}"
      for ty in [mkConst `GI.RAM.Program, mkConst `Nat, mkConst `Nat] do
        let .app (.app (.const `Exists _) a) (.lam _ t p .default) := x |
          throwError "Expected a shared witness in {name}"
        let .app (.app (.const `Exists _) b) (.lam _ u q .default) := y |
          throwError "Expected a witness in {source}"
        unless a == ty && b == ty && t == ty && u == ty do throwError "Changed witness type"
        x := p
        y := q
      let .app (.app (.const `And []) left) right := x | throwError "Expected both clauses"
      let clause := if source == normalized then left else right
      unless clause == y do throwError "Changed specification from {source}"
    let deps := joint.value.getUsedConstantsAsSet
    let required ← if name == `GI.Verification.enumeration_joint_of_catalogue then
        pure [normalized, `GI.EnumerationEvaluator.pointwise_iff]
      else do
        let some (.thmInfo composition) := env.find? `GI.UniformEnumerationGI.joint |
          throwError "Missing pointwise composition"
        let proof := composition.value.getUsedConstantsAsSet
        for key in [`GI.UniformEnumerationGI.normalized, `GI.EnumerationEvaluator.pointwise_iff] do
          unless proof.contains key do throwError "Missing joint dependency {key}"
        let premise := if count == 1 then `GI.enumeration_of_cfsg else `GI.enumeration_of_catalogue
        pure [premise, `GI.UniformEnumerationGI.joint]
    for n in required do
      unless deps.contains n do throwError "Missing direct dependency {n} in {name}"
    for ax in ← collectAxioms name do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {name}"
    logInfo m!"Checked both specifications with one shared triple in {name}."

#check GI.enumeration_joint_of_cfsg
#check GI.Verification.enumeration_joint_of_catalogue
#print axioms GI.enumeration_joint_of_cfsg
#print axioms GI.enumeration_joint_of_catalogue
#print axioms GI.Verification.enumeration_joint_of_catalogue
