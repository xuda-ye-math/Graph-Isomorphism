import GITheory.Auxiliary.SingleExponential.Recursion.Delay
import GITheory.Auxiliary.SingleExponential.Representation.Vector
import GITheory.Auxiliary.SingleExponential.Recursion.Path
import GIReduce.Auxiliary.SingleExponential.Recursion.Solve
import Lean.Util.CollectAxioms

/-!
# Separation, recursive requests and visiting repeated probes

The cardinality bounds below concern mathematical sets. The execution
test counts the displayed query fees. A physical solver must separately
pay to construct the sets and to implement every local transformation.
-/

set_option autoImplicit false

namespace GI.Verification.SingleExponentialRecursion
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra.Transport
open Recursion Equiv

section
open Coloring

variable {X : Type} [Fintype X] [DecidableEq X]

example : Nat.card (Domain X) ≤ 2 ^ (8003 * Fintype.card X) := domain_card X

example {K H : Subgroup (Perm X)}
    (h : ∀ x y, (∃ k ∈ K, move X k x = y) ↔ ∃ k ∈ H, move X k x = y) :
    K = H := universal h

-- Check the direction needed when passing from an orbit condition to
-- membership in the original subgroup.
example (K : Subgroup (Perm X)) (g : Perm X)
    (h : ∀ x, ∃ k ∈ K, move X g x = move X k x) : g ∈ K := by
  rw [← orbitPreserving_eq K]
  exact h

open GI.Auxiliary.SingleExponential.Representation.Label

example (n : ℕ) : Nat.card (Coord X n) ≤ 2 ^ (16006 * Fintype.card X) + n :=
  coord_bound X n

example {G L : Type} [Group G] (ρ : G →* Perm L) (π : G →* Perm X)
    (tag : Classes ρ ↪ (Fin (digits ρ) → Bool)) (hπ : Function.Injective π)
    (x y : L) (a : ZMod 2)
    (h : a • vector ρ π tag (ZMod 2) x = vector ρ π tag (ZMod 2) y) :
    x = y ∧ a = 1 :=
  distinct ρ π tag (ZMod 2) hπ h
end

section

variable {C c : ℕ} {B : History C} {P : Type} {read : P → Instance}

example (x : Recursion.Size C) : x.weight c =
    4 * 2 ^ (4 * (514 + C + c + c * (16 * (c + 2) + 1)) * x.s + 2 * x.mass + x.forest) *
      x.M ^ (16 * (c + 2) + 1) := rfl

example {x y : Recursion.Size C} {i d b : ℕ} (p : Size.Path c x y i d b) :
    i ≤ 2 ^ (C * (4 * x.s)) ∧ d ≤ 1024 * x.s ∧
    y.M ≤ 2 ^ (c * (4 * x.s)) * x.M ∧
    b ≤ (2 ^ (c * (4 * x.s)) * x.M) ^ 16 := p.bounds

example (D : Contract B read c) (p : P) (l : List (read p).G) (h : listGroup l = ⊤) :
    answers (D.answer p l h) = (read p).T ∧
    (D.solve (Contract.root p l h)).visits ≤
      2 ^ (2 + (Size.rate c C + 512 + C) * (read p).degree) *
        (read p).M ^ (16 * (c + 2) + 1) :=
  ⟨D.answer_exact p l h,D.root_visits p l h⟩

-- Two identical requests are two visits, even if the replies are equal.
private def twice : Query (fun _ : Unit => Bool) Bool :=
  .charge 3 (.ask () fun a => .ask () fun b => .done (a && b))

private def result : Execution Unit Bool :=
  Execution.run (Reply := fun _ : Unit => Bool) (fun _ => (true,Receipt.one 7)) twice

example : result.value = true := rfl
example : result.requests = [(),()] := rfl
example : result.bill.visits = 3 := rfl
example : result.bill.charged = 17 := rfl
example : result.bill.peak = 7 := rfl

end

-- An orbit entry is converted only on a normalized translate. The
-- intermediate charge retains the parent data and drops on conversion.
example {M r t : ℕ} (ht : 2 ≤ t) (hr : 0 < r) (h : t * r ^ 2 ≤ M ^ 2) :
    t * Delay.charge M r ^ 16 ≤ (8 * M) ^ 16 ∧
    8 * r < Delay.charge M r ∧ M < Delay.charge M r ^ 2 :=
  ⟨Delay.saving ht hr h, Delay.fits ht h, Delay.storage M hr⟩

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  for name in [``Delay.saving, ``Delay.fits, ``Delay.storage,
      `GI.Auxiliary.SingleExponential.Coloring.primitive,
      `GI.Auxiliary.SingleExponential.Coloring.universal,
      `GI.Auxiliary.SingleExponential.Coloring.domain_card,
      `GI.Auxiliary.SingleExponential.Representation.Label.distinct,
      `GI.Auxiliary.SingleExponential.Representation.Label.equivariant,
      `GI.Auxiliary.SingleExponential.Recursion.Size.Path.bounds,
      `GI.Auxiliary.SingleExponential.Recursion.Contract.root_visits,
      `GI.Auxiliary.SingleExponential.Recursion.Contract.answer_exact,
      `GI.Auxiliary.SingleExponential.Recursion.Contract.answer_short,
      `GI.Auxiliary.SingleExponential.Recursion.Execution.fee] do
    for ax in ← collectAxioms name do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {ax} in {name}"

#print axioms GI.Auxiliary.SingleExponential.Coloring.universal
#print axioms GI.Auxiliary.SingleExponential.Representation.Label.distinct
#print axioms GI.Auxiliary.SingleExponential.Recursion.Contract.root_visits
#print axioms GI.Auxiliary.SingleExponential.Recursion.Contract.answer_exact

end GI.Verification.SingleExponentialRecursion
