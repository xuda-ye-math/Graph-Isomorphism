import Isomorphism.SingleExponential.Evaluator
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-!
# Literal joint specification and mutation checks

The reference below spells out both clauses independently of the
library equivalence. Expression equality compares every binder,
the initial state, the precise price and both output tests.
-/

set_option autoImplicit false
namespace GI.Verification.SingleExponentialEvaluator

open EnumerationEvaluator (wire labels)

theorem literal (h : UniformSingleExponentialGI) :
    ∃ (p : RAM.Program) (a b : ℕ),
      (∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        Answers p G H input (2 ^ (a * d) * (n + 2) ^ b)) ∧
      (∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (r s : Fin n → List (Fin n)),
        (∀ i, (r i).Nodup ∧ ∀ j, j ∈ r i ↔ G.Adj i j) →
        (∀ i, (s i).Nodup ∧ ∀ j, j ∈ s i ↔ H.Adj i j) →
        let w := wire r s
        let d := max (Finset.univ.sup fun i => (r i).length)
                     (Finset.univ.sup fun i => (s i).length)
        let limit := 2 ^ (a * d) * (n + 2) ^ b
        ∃ c final, RAM.run limit
            ⟨[p], ⟨fun i => if i = 0 then w else [], fun _ => false⟩⟩ =
            some (c, final) ∧
          w.length + c + (final.reg 1).length ≤ limit ∧
          ((final.reg 1 = [false] ∧ ∀ σ : Equiv.Perm (Fin n),
              ¬ (∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j))) ∨
            ∃ σ : Equiv.Perm (Fin n),
              final.reg 1 = true :: labels (List.ofFn σ) ∧
              ∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j))) :=
  h.joint

open Lean

private def clauses (body : Expr) : Option (Expr × Expr) := do
  let mut cursor := body
  for ty in [mkConst `GI.RAM.Program, mkConst `Nat, mkConst `Nat] do
    let .app (.app (.const `Exists _) domain) (.lam _ binder tail .default) := cursor | none
    guard (domain == ty && binder == ty)
    cursor := tail
  let .app (.app (.const `And []) left) right := cursor | none
  return (left, right)

private def accepts (reference goal : Expr) : Bool :=
  reference == goal && (clauses goal).isSome

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let some (.thmInfo spec) := env.find? `GI.Verification.SingleExponentialEvaluator.literal |
    throwError "Missing the reference specification"
  let .forallE _ _ reference .default := spec.type | throwError "Malformed reference theorem"
  let some (.thmInfo joint) := env.find? `GI.UniformSingleExponentialGI.joint |
    throwError "Missing the joint theorem"
  let .forallE _ hyp body .default := joint.type | throwError "Missing the algorithm premise"
  unless joint.levelParams.isEmpty && hyp == mkConst `GI.UniformSingleExponentialGI &&
      !body.hasLooseBVars && accepts reference body do
    throwError "The algorithm, exponents, charge, input or output changed"
  let some (left, right) := clauses reference | throwError "Malformed reference specification"
  let some (.thmInfo equiv) := env.find? `GI.SingleExponentialEvaluator.pointwise_iff |
    throwError "Missing the fixed-program equivalence"
  let mut cursor := equiv.type
  for ty in [mkConst `GI.RAM.Program, mkConst `Nat, mkConst `Nat] do
    let .forallE _ binder tail .default := cursor | throwError "Missing a fixed parameter"
    unless binder == ty do throwError "Changed the fixed parameter order"
    cursor := tail
  unless equiv.levelParams.isEmpty && cursor == mkApp2 (mkConst `Iff) left right do
    throwError "Changed a clause in the fixed-program equivalence"
  let deps := joint.value.getUsedConstantsAsSet
  unless deps.contains `GI.UniformSingleExponentialGI.normalized &&
      deps.contains `GI.SingleExponentialEvaluator.pointwise_iff do
    throwError "Missing the normalization or measured execution proof"
  let some (.thmInfo old) := env.find? `GI.UniformEnumerationGI.joint |
    throwError "Missing the enumeration comparison"
  let .forallE _ _ slower .default := old.type | throwError "Changed enumeration comparison"
  let .app (.app ex p) (.lam pn _ (.app (.app _ a) (.lam an _ rest _)) _) := body |
    throwError "Missing the common witnesses"
  let swapped := mkApp2 ex a (.lam an a (mkApp2 ex p
    (.lam pn p (rest.instantiate #[mkBVar 1, mkBVar 0]) .default)) .default)
  let oracle := mkForall `oracle .default hyp body
  -- The only conjunction with an equality followed by a universal
  -- adjacency condition on two vertices is the positive witness test.
  let unchecked := body.replace fun e => match e with
    | .app (.app (.const `And []) eq) (.forallE _ _ (.forallE ..) _) =>
      if eq.isAppOf `Eq then some eq else none
    | _ => none
  for (label, bad) in [("additional oracle", oracle), ("enumeration rate", slower),
      ("swapped witnesses", swapped), ("missing witness validity", unchecked)] do
    if accepts reference bad then throwError "Undetected mutation {label}"
    logInfo m!"Rejected {label}."
  for target in [`GI.UniformSingleExponentialGI.joint, `GI.SingleExponentialEvaluator.pointwise_iff,
      `GI.SingleExponentialEvaluator.evaluator_iff] do
    for ax in ← collectAxioms target do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {ax} of {target}"
  logInfo "Checked both literal clauses with a single program and shared exponents."

#check GI.UniformSingleExponentialGI.joint
#print axioms GI.SingleExponentialEvaluator.pointwise_iff
#print axioms GI.SingleExponentialEvaluator.evaluator_iff
#print axioms GI.UniformSingleExponentialGI.joint

end GI.Verification.SingleExponentialEvaluator
