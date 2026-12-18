import GIReduce.Bound.Height.Initial.Scale
import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Vector.Attachment
import GIReduce.Bound.Ordinary.Enlarge.Solver.Mixed.Vector.Cyclic

/-!
# Audit of the quartic top extension

Both logarithmic charges must fit the same parameter polynomial, including
when the number of previous extensions is maximal. The exponent depends
only on the input monomial. The last charge is paid once more.
-/

namespace GI.Verify.QuarticTopCredit

open GI.Bound GI.Bound.CurrentTop GI.Faithful.Ordinary.Frame

set_option exponentiation.threshold 1024

theorem local_budget (p : Monomial) (d b n : ℕ)
    (hb : b ≤ p.eval (Scales.mk d).P n) :
    32 * eta d * Nat.clog 2 b ≤ 2 ^ 20 * (d + 2 + Nat.clog 2 b) ^ 4 ∧
    64 * eta d * Nat.clog 2 b ≤ 2 ^ 20 * (d + 2 + Nat.clog 2 b) ^ 4 ∧
    2 ^ 20 * (d + 2 + Nat.clog 2 b) ^ 4 ≤
      2 ^ 20 * (p.param + p.size + 1) ^ 4 * (d + 2 + Nat.clog 2 n) ^ 8 :=
  ⟨primitive_allowance d b, terminal_allowance d b, allowance_bound hb⟩

theorem uniform (p : Monomial) :
    ∃ c : ℕ, ∀ (d n b h : ℕ), h ≤ GI.Bound.HeightScale.rankPower * Nat.log 2 n →
      b ≤ p.eval (Scales.mk d).P n →
      (h + 1) * (2 ^ 20 * (d + 2 + Nat.clog 2 b) ^ 4) ≤
        (d + 2 + Nat.clog 2 n) ^ c := by
  refine ⟨GI.Bound.HeightScale.logPower + exponent p, ?_⟩
  intro d n b h hh hb
  exact (Nat.mul_le_mul_left (h + 1) (allowance_bound hb)).trans (original_total hh)

theorem terminal {p : Monomial} {d n : ℕ} {t : Tasks.TaskTree} {y : Tasks.Label}
    {v j b : ℕ} (ht : Tasks.Initial t n)
    (tr : Trace p d n t.label 0 y v) (hb : b + 1 ≤ p.eval (Scales.mk d).P n)
    (hj : j ≤ v + 2 ^ 20 * (d + 2 + Nat.clog 2 (b + 1)) ^ 4) :
    j ≤ (d + 2 + Nat.clog 2 n) ^ exponent p :=
  index_bound_wide tr ht hb hj

#print axioms local_budget
#print axioms uniform
#print axioms terminal
#print axioms Mixed.Edge.attachment
#print axioms Mixed.Edge.attachment_wide
#print axioms Mixed.Vector.attachment
#print axioms Mixed.Vector.attachment_wide
#print axioms Mixed.Reached.terminal
#print axioms Mixed.Reached.terminal_wide
#print axioms Mixed.Vector.terminal_index
#print axioms Mixed.Vector.terminal_index_wide

end GI.Verify.QuarticTopCredit
