import Isomorphism.Enumeration.Catalogue
import CFSG.Milestones.CFSG_exhaustiveness
import CFSG.RankThree.PartOne.TCB.Sporadic
import CFSG.RankThree.PartOne.SPOR.Final
import Lean.Util.CollectAxioms

/-!
# Graph isomorphism with an enumeration degree exponent

This entry needs the full AxiomMath/CFSG build. Each theorem supplies the
three classification results directly to the corresponding local reduction.
The compact project checks the conditional applications in Smoke.lean.
-/

set_option autoImplicit false

namespace GI

/-- One program and fixed natural constants C, a and b, with C positive,
work for all encoded graph pairs within C * 2 ^ (a * (d * Nat.clog 2 (d + 2))) * (n + 2) ^ b. -/
theorem enumeration_main : UniformEnumerationGI :=
  enumeration_of_catalogue
    _root_.CFSG.Milestones.cfsg_exhaustiveness
    _root_.CFSG.RankThree.PartOne.TCB.nonempty_carrier_mulEquiv_group
    _root_.CFSG.RankThree.PartOne.SPOR.schreierFor_catalog

/-- The polynomial factor absorbs the constant even at maximum degree zero. -/
theorem enumeration_explicit :
    ∃ (p : RAM.Program) (a b : ℕ),
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        Answers p G H input (2 ^ (a * (d * Nat.clog 2 (d + 2))) * (n + 2) ^ b) :=
  enumeration_explicit_of_catalogue
    _root_.CFSG.Milestones.cfsg_exhaustiveness
    _root_.CFSG.RankThree.PartOne.TCB.nonempty_carrier_mulEquiv_group
    _root_.CFSG.RankThree.PartOne.SPOR.schreierFor_catalog

open EnumerationEvaluator

/-- Start with the encoded rows in register zero. The charge includes the
input length, the cost of the run and the length of the answer in register one.
The bound uses the maximum row length of the two graphs. -/
theorem enumeration_run :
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
  enumeration_run_of_catalogue
    _root_.CFSG.Milestones.cfsg_exhaustiveness
    _root_.CFSG.RankThree.PartOne.TCB.nonempty_carrier_mulEquiv_group
    _root_.CFSG.RankThree.PartOne.SPOR.schreierFor_catalog

end GI

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let some (.thmInfo equiv) := env.find? `GI.EnumerationEvaluator.evaluator_iff |
    throwError "Missing evaluator equivalence"
  let .app (.app (.const `Iff []) lhs) rhs := equiv.type |
    throwError "Expected two evaluator statements"
  let targets := #[`GI.enumeration_main, `GI.enumeration_explicit, `GI.enumeration_run]
  let sources := #[`GI.enumeration_of_catalogue, `GI.enumeration_explicit_of_catalogue,
    `GI.enumeration_run_of_catalogue]
  let inputs := #[`CFSG.Milestones.cfsg_exhaustiveness,
    `CFSG.RankThree.PartOne.TCB.nonempty_carrier_mulEquiv_group,
    `CFSG.RankThree.PartOne.SPOR.schreierFor_catalog]
  for target in targets, src in sources, goal in #[mkConst `GI.UniformEnumerationGI, lhs, rhs] do
    let some (.thmInfo info) := env.find? target | throwError "Missing {target}"
    unless info.levelParams.isEmpty && info.type == goal do
      throwError "Unexpected conclusion or extra hypothesis on {target}"
    unless info.value.consumeMData == mkAppN (mkConst src) (inputs.map fun n => mkConst n) do
      throwError "Expected a direct application of {src} to the three classification proofs"
    for ax in ← collectAxioms target do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {target}"

#print axioms GI.enumeration_main
#print axioms GI.enumeration_explicit
#print axioms GI.enumeration_run
