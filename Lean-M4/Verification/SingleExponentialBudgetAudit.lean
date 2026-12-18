import Isomorphism.SingleExponential.Evaluator
import Lean.Util.CollectAxioms

/-!
# Degree zero, uniformity and fixed cutoffs

All constants precede the graph and the chosen presentation.
This audit checks their positions and the literal cost even when
the input order or the measured degree vanishes.
-/

set_option autoImplicit false

open GI

example : UniformSingleExponentialGI ↔
    ∃ (p : RAM.Program) (C a b : ℕ), 0 < C ∧
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        Answers p G H input (C * 2 ^ (a * d) * (n + 2) ^ b) :=
  Iff.rfl

example (C a b n : ℕ) : SingleExponentialBudget C a b n 0 = C * (n + 2) ^ b := by
  simp [SingleExponentialBudget]

example (a b : ℕ) : SingleExponentialBudget 1 a b 0 0 = 2 ^ b := by
  simp [SingleExponentialBudget]

example (C a b n d δ : ℕ) (h : δ ≤ d) :
    C * 2 ^ (a * max 5 δ) * (n + 2) ^ b ≤
      2 ^ (a * d) * (n + 2) ^ (b + 5 * a + Nat.clog 2 C) :=
  SingleExponential.budget_cutoff_normalized 5 h

example (a : ℕ) : Computable (fun d : ℕ => (2 : ℕ) ^ (a * d)) :=
  (single_exponential_factor a).1.to_comp

example (r s : Rows 0) : actualDegree r s = 0 := by
  simp [actualDegree, Rows.degree]

example (p : RAM.Program) (C a b : ℕ) :
    (∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      Answers p G H input (C * 2 ^ (a * d) * (n + 2) ^ b)) ↔
    ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (r s : Rows n),
      Presents r G → Presents s H →
      ∃ ans, Correct G H ans ∧ RAM.RunsIn p (encodeInput r s) ((Codec.answer n).put ans)
        (C * 2 ^ (a * max (Finset.univ.sup fun i => (r i).length)
          (Finset.univ.sup fun i => (s i).length)) * (n + 2) ^ b) :=
  SingleExponential.iff_actual_rows p C a b

open Lean

run_cmd do
  for name in [`GI.single_exponential_factor, `GI.single_exponential_iff_rows,
      `GI.uniform_single_exponential_iff_rows, `GI.SingleExponential.budget_mono,
      `GI.SingleExponential.budget_internal, `GI.SingleExponential.budget_normalized,
      `GI.SingleExponential.budget_cutoff_normalized, `GI.SingleExponential.iff_actual_rows,
      `GI.UniformSingleExponentialGI.normalized, `GI.UniformSingleExponentialGI.fpt,
      `GI.UniformSingleExponentialGI.enumeration] do
    for ax in ← collectAxioms name do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {ax} of {name}"

#print axioms GI.single_exponential_factor
#print axioms GI.SingleExponential.budget_cutoff_normalized
#print axioms GI.SingleExponential.iff_actual_rows
#print axioms GI.UniformSingleExponentialGI.normalized
#print axioms GI.UniformSingleExponentialGI.enumeration
