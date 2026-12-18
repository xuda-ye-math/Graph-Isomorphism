import Isomorphism.Enumeration.Consequences
import Isomorphism.Enumeration.Evaluator

/-!
# Exact coefficient, low degrees and uniform quantifier order
-/

open GI

example : UniformEnumerationGI ↔
    ∃ (p : RAM.Program) (C a b : ℕ), 0 < C ∧
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        Answers p G H input (C * 2 ^ (a * (d * Nat.clog 2 (d + 2))) * (n + 2)^b) :=
  Iff.rfl

example (C a b n : ℕ) : EnumerationBudget C a b n 0 = C * (n + 2)^b := by
  simp [EnumerationBudget, Enumeration.degreeExponent]

example (a b : ℕ) : EnumerationBudget 1 a b 0 0 = 2^b := by
  simp [EnumerationBudget, Enumeration.degreeExponent]

example (a : ℕ) : Computable (fun d : ℕ => (2 : ℕ) ^ (a * (d * Nat.clog 2 (d + 2)))) :=
  (enumeration_factor a).1.to_comp

#print axioms GI.Enumeration.budget_mono
#print axioms GI.Enumeration.budget_internal
#print axioms GI.Enumeration.budget_normalized
#print axioms GI.Enumeration.iff_actual_rows
#print axioms GI.Enumeration.clog_primrec
#print axioms GI.enumeration_factor
#print axioms GI.uniform_enumeration_iff_rows
#print axioms GI.UniformEnumerationGI.normalized
#print axioms GI.UniformEnumerationGI.joint
#print axioms GI.UniformEnumerationGI.fpt
#print axioms GI.UniformEnumerationGI.quartic
