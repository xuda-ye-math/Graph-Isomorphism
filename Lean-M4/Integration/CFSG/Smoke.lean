import Isomorphism.Enumeration.Catalogue
import Lean.Util.CollectAxioms

/-!
# Conditional applications of the catalogue theorems

The three results from AxiomMath/CFSG are explicit parameters. The small
excerpt below gives Schreier's statement its own inner subgroup, normality
proof and quotient. The applications must elaborate without a conversion
lemma or a stronger hypothesis.
-/

set_option autoImplicit false

namespace GI.CatalogueSmoke

-- Adapted from AxiomMath/CFSG, Apache 2.0 (see the CFSG license).
-- The declarations share a new namespace and omit module visibility attributes.
abbrev GroupProp : Type 1 := ∀ (G : Type) [Group G], Prop

noncomputable def inner (G : Type*) [Group G] : Subgroup (MulAut G) :=
  (MulAut.conj : G →* MulAut G).range

theorem inner_normal (G : Type*) [Group G] : (inner G).Normal := by
  constructor
  intro automorphism hautomorphism conjugator
  obtain ⟨element, rfl⟩ := hautomorphism
  refine ⟨conjugator element, ?_⟩
  apply MulEquiv.ext
  intro member
  change conjugator element * member * (conjugator element)⁻¹ =
    conjugator (element * conjugator.symm member * element⁻¹)
  rw [map_mul, map_mul, map_inv, conjugator.apply_symm_apply]

noncomputable instance innerNormal (G : Type*) [Group G] : (inner G).Normal :=
  inner_normal G

noncomputable abbrev Outer (G : Type*) [Group G] := MulAut G ⧸ inner G

def SchreierFor (C : GroupProp) : Prop :=
  ∀ (X : Type) [Group X] [Finite X] [IsSimpleGroup X], (∃ a b : X, a * b ≠ b * a) → C X →
    Group.IsSolvable (Outer X)

open _root_.CFSG.Blueprint GI.EnumerationEvaluator

example (G : Type) [Group G] : inner G = Simple.inner G := rfl
example (G : Type) [Group G] : Outer G = Simple.Outer G := rfl

example : SchreierFor Catalog =
    (∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T],
      (∃ x y : T, x * y ≠ y * x) → Catalog T →
        Group.IsSolvable (MulAut T ⧸ Simple.inner T)) := rfl

example : UniformEnumerationGI =
    (∃ (p : RAM.Program) (C a b : ℕ), 0 < C ∧
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        Answers p G H input (C * 2 ^ (a * (d * Nat.clog 2 (d + 2))) * (n + 2) ^ b)) := rfl

variable (exhaustive : ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G], Catalog G)
  (sporadic : ∀ (s : TauCeti.SporadicName), Nonempty (NativeSporadic.Carrier s ≃* s.Group))
  (schreier : SchreierFor Catalog)

include exhaustive sporadic schreier

theorem enumeration_main : UniformEnumerationGI :=
  enumeration_of_catalogue exhaustive sporadic schreier

theorem enumeration_explicit :
    ∃ (p : RAM.Program) (a b : ℕ),
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        Answers p G H input (2 ^ (a * (d * Nat.clog 2 (d + 2))) * (n + 2) ^ b) :=
  enumeration_explicit_of_catalogue exhaustive sporadic schreier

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
  enumeration_run_of_catalogue exhaustive sporadic schreier

end GI.CatalogueSmoke

open Lean

-- Check all three arguments, the entire application term and each conclusion.
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let some (.thmInfo equiv) := env.find? `GI.EnumerationEvaluator.evaluator_iff |
    throwError "Missing evaluator equivalence"
  let .app (.app (.const `Iff []) lhs) rhs := equiv.type |
    throwError "Expected two evaluator statements"
  let tests := #[`GI.CatalogueSmoke.enumeration_main, `GI.CatalogueSmoke.enumeration_explicit,
    `GI.CatalogueSmoke.enumeration_run]
  let sources := #[`GI.enumeration_of_catalogue, `GI.enumeration_explicit_of_catalogue,
    `GI.enumeration_run_of_catalogue]
  for test in tests, src in sources, goal in #[mkConst `GI.UniformEnumerationGI, lhs, rhs] do
    let some (.thmInfo info) := env.find? test | throwError "Missing {test}"
    let some (.thmInfo origin) := env.find? src | throwError "Missing {src}"
    unless info.levelParams.isEmpty && origin.levelParams.isEmpty do
      throwError "Unexpected universe parameters on {test} or {src}"
    let mut result := info.type
    let mut proof := info.value
    let mut source := origin.type
    for i in [:3] do
      let .forallE _ a rest .default := result | throwError "Missing argument {i+1} of {test}"
      let .forallE _ b tail .default := source | throwError "Missing argument {i+1} of {src}"
      let .lam _ _ body .default := proof.consumeMData | throwError "Expected a lambda in {test}"
      unless !rest.hasLooseBVars && !tail.hasLooseBVars && Kernel.isDefEqGuarded env {} a b do
        throwError "Incompatible classification input {i+1} of {test}"
      result := rest
      source := tail
      proof := body
    unless result == goal && source == goal do throwError "Changed conclusion of {test}"
    unless proof.consumeMData == mkApp3 (mkConst src) (mkBVar 2) (mkBVar 1) (mkBVar 0) do
      throwError "Expected a direct application of {src} to all three inputs"
    for ax in ← collectAxioms test do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {test}"
  logInfo "Verified three conditional applications and their enumeration bounds."

#print axioms GI.CatalogueSmoke.enumeration_main
#print axioms GI.CatalogueSmoke.enumeration_explicit
#print axioms GI.CatalogueSmoke.enumeration_run
