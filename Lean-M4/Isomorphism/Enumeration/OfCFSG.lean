import GITheory.FPT.Classification
import Isomorphism.Enumeration.Labels
import Isomorphism.Enumeration.Consequences
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Complete

/-!
# Graph isomorphism with an enumeration bound on the degree

The implementation of the ordered chief chart is fixed before the
classification hypothesis is used. One finite program and the same
two exponents work on arbitrary encoded inputs and on concrete
adjacency lists. The second specification expands both the starting
state and the exact charge for the final output register.
-/

namespace GI

open RAM.First.Quartic.Inflation.Affine.Terminal

/-- The two formulas use the same chart as the lifted matching and
ordinary comparison programs. -/
theorem enumeration_of_factors (h : CFSG.Factors) : UniformEnumerationGI :=
  Enumeration.of_fixed h fixed_visible

/-- The classification is the only external premise. -/
theorem enumeration_of_cfsg (h : CFSG) : UniformEnumerationGI :=
  enumeration_of_factors h.factors

/-- All input quantifiers follow the program and the two absolute exponents. -/
theorem enumeration_explicit_of_cfsg (h : CFSG) :
    ∃ (p : RAM.Program) (a b : ℕ),
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        Answers p G H input (2 ^ (a * (d * Nat.clog 2 (d + 2))) * (n + 2) ^ b) :=
  (enumeration_of_cfsg h).normalized

open EnumerationEvaluator

/-- With the largest row length as the degree, the budget covers the
input, the transition cost and the output in register one. -/
theorem enumeration_run_of_cfsg (h : GI.CFSG) :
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
  evaluator_iff.mp (enumeration_explicit_of_cfsg h)

/-- The same program and both exponents work for every common degree
bound and for direct execution on the two ordered adjacency lists. -/
theorem enumeration_joint_of_cfsg (h : GI.CFSG) :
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
  (enumeration_of_cfsg h).joint

end GI
