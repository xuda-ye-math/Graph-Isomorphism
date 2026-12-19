import Isomorphism.SingleExponential.OfCFSG
import GITheory.FPT.Blueprint
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-!
# Classification, program and output of the single-exponential algorithm

Check the exported signature against both an independently written
specification and the fixed-program evaluator equivalence. Expand the
charged run on arbitrary presentations as a separate test. The tests
below also distinguish the installation proof from its reductions.
-/

set_option autoImplicit false

namespace GI.Verification.SingleExponentialOfCFSG

open EnumerationEvaluator

theorem literal (h : GI.CFSG) :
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
  single_exponential_joint_of_cfsg h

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
              2 ^ (a * d) * (n + 2) ^ b := by
  obtain ⟨p, a, b, run⟩ := single_exponential_explicit_of_cfsg h
  refine ⟨p, a, b, ?_⟩
  intro n d G H r s hG hH hr hs
  obtain ⟨ans, ok, cost⟩ := answers_iff.mp (run n d G H _ hG hH ⟨r, s, hr, hs, rfl⟩)
  refine ⟨ans, ?_, cost⟩
  cases ans <;> exact ok

/-- An external classification library can supply the three catalogue
facts to the factor lemma without changing the program. This is only an
application check on types. -/
example
    (exhaustive : ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T],
      _root_.CFSG.Blueprint.Catalog T)
    (sporadic : ∀ s : TauCeti.SporadicName,
      Nonempty (_root_.CFSG.Blueprint.NativeSporadic.Carrier s ≃* s.Group))
    (schreier : ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T],
      (∃ x y : T, x * y ≠ y * x) → _root_.CFSG.Blueprint.Catalog T →
        Group.IsSolvable (MulAut T ⧸ Simple.inner T)) :
    UniformSingleExponentialGI :=
  single_exponential_of_factors (CFSG.factors_of_catalogue exhaustive sporadic schreier)

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let theoremInfo : Name → Elab.Command.CommandElabM TheoremVal := fun n => do
    let some (.thmInfo info) := env.find? n | throwError "Missing theorem {n}"
    unless info.levelParams.isEmpty do throwError "Unexpected universe parameter at {n}"
    return info
  let literal ← theoremInfo `GI.Verification.SingleExponentialOfCFSG.literal
  let joint ← theoremInfo `GI.single_exponential_joint_of_cfsg
  unless joint.type == literal.type do throwError "Changed joint graph specification"
  let .forallE _ _ goal .default := literal.type | throwError "Malformed reference"
  let evaluator ← theoremInfo `GI.SingleExponentialEvaluator.evaluator_iff
  let .app (.app (.const `Iff []) left) right := evaluator.type |
    throwError "The evaluator must be an equivalence"
  for (name, expected) in [(`GI.single_exponential_of_cfsg, mkConst `GI.UniformSingleExponentialGI),
      (`GI.single_exponential_explicit_of_cfsg, left),
      (`GI.single_exponential_run_of_cfsg, right),
      (`GI.single_exponential_joint_of_cfsg, goal)] do
    let thm ← theoremInfo name
    let .forallE _ input out .default := thm.type | throwError "Missing premise at {name}"
    unless input == mkConst `GI.CFSG && out == expected && !out.hasLooseBVars do
      throwError "Expected GI.CFSG alone followed by the exact conclusion at {name}"
  for (name, required) in [
      (`GI.single_exponential_joint_of_cfsg,
        [`GI.single_exponential_of_cfsg, `GI.UniformSingleExponentialGI.joint]),
      (`GI.single_exponential_of_cfsg,
        [`GI.single_exponential_of_factors, `GI.CFSG.factors]),
      (`GI.single_exponential_of_factors,
        [`GI.SingleExponential.of_physical_auxiliary, `GI.SingleExponential.installedSolver,
         `GI.SingleExponential.installedSolver_physical]),
      (`GI.SingleExponential.installedSolver_physical,
        [`GI.SingleExponential.physical_components, `GI.SingleExponential.installedEngine_renders]),
      (`GI.single_exponential_regression_of_cfsg,
        [`GI.single_exponential_of_cfsg, `GI.UniformSingleExponentialGI.regression])] do
    let info ← theoremInfo name
    let deps := info.value.getUsedConstantsAsSet
    for n in required do
      unless deps.contains n do throwError "Proof of {name} no longer reaches {n} directly"
  for n in [`GI.single_exponential_joint_of_cfsg, `GI.single_exponential_regression_of_cfsg,
      `GI.Verification.SingleExponentialOfCFSG.explicit, `GI.SingleExponential.installedSolver_physical] do
    for ax in ← collectAxioms n do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {n}"
  logInfo "Verified four exact applications under GI.CFSG alone and the installed solver."

#check GI.single_exponential_joint_of_cfsg
#print axioms GI.SingleExponential.installedEngine_renders
#print axioms GI.SingleExponential.installedSolver_physical
#print axioms GI.single_exponential_of_cfsg
#print axioms GI.single_exponential_explicit_of_cfsg
#print axioms GI.single_exponential_run_of_cfsg
#print axioms GI.single_exponential_joint_of_cfsg
#print axioms GI.single_exponential_regression_of_cfsg
#print axioms GI.Verification.SingleExponentialOfCFSG.explicit

end GI.Verification.SingleExponentialOfCFSG
