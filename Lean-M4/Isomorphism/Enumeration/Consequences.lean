import GIModel.EnumerationFactor
import Isomorphism.Enumeration.Budget
import Isomorphism.Quartic.Window

/-!
# Consequences for the earlier complexity interfaces

Enlarging the upper bound changes neither the machine nor the
interpretation of its output. The coefficient below also handles the
exceptional values zero and one of the degree.
-/

namespace GI

theorem Enumeration.degree_le_quartic (d : ℕ) :
    degreeExponent d ≤ 3 * d ^ 4 := by
  by_cases h : d = 0
  · simp [h,degreeExponent]
  have hd : 0 < d := Nat.pos_of_ne_zero h
  have hl : Nat.clog 2 (d + 2) ≤ d + 2 :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  calc
    degreeExponent d ≤ d * (3 * d) := Nat.mul_le_mul_left _ (by omega)
    _ = 3 * d ^ 2 := by rw [pow_two,Nat.mul_left_comm]
    _ ≤ 3 * d ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd (by decide))

theorem Enumeration.budget_le_quartic (C a b n d : ℕ) :
    EnumerationBudget C a b n d ≤ QuarticBudget C (a * 3) b n d := by
  rw [EnumerationBudget,QuarticBudget,Nat.mul_assoc a 3]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (degree_le_quartic d))))

theorem UniformEnumerationGI.quartic (h : UniformEnumerationGI) : UniformQuarticGI := by
  obtain ⟨p,C,a,b,hC,run⟩ := h
  refine ⟨p,C,a*3,b,hC,?_⟩
  intro n d G H input hG hH henc
  obtain ⟨reply,correct,hp⟩ := answers_iff.mp (run n d G H input hG hH henc)
  exact answers_iff.mpr ⟨reply,correct,hp.mono (Enumeration.budget_le_quartic C a b n d)⟩

/-- Forget the shape of the coefficient only after proving the exact
function of the degree primitive recursive. -/
theorem UniformEnumerationGI.fpt (h : UniformEnumerationGI) : UniformFPTGI := by
  obtain ⟨p,a,b,run⟩ := h.normalized
  obtain ⟨effective,positive⟩ := enumeration_factor a
  exact ⟨p,_,b,effective.to_comp,positive,run⟩

end GI
