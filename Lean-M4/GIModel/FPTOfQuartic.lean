import GIModel.FPT
import GIModel.Quartic

/-!
# Reuse of the stronger quartic running time

Leave this implication separate from the public target so that the target
does not import the specialized complexity bound.
-/

namespace GI

/-- The coefficient in the former interface is computable without advice. -/
theorem UniformQuarticGI.fpt (old : UniformQuarticGI) : UniformFPTGI := by
  obtain ⟨p, C, a, b, hC, h⟩ := old
  refine ⟨p, fun d => C * 2 ^ (a * d ^ 4), b, ?_, ?_, h⟩
  · have power : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
      Primrec₂.unpaired'.1 Nat.Primrec.pow
    exact (Primrec.nat_mul.comp (Primrec.const C)
      (power.comp (Primrec.const 2)
        (Primrec.nat_mul.comp (Primrec.const a)
          (power.comp Primrec.id (Primrec.const 4))))).to_comp
  · intro d
    exact Nat.mul_pos hC (Nat.pow_pos (by decide))

end GI
