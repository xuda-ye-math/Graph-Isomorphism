import Isomorphism.Quartic.Conditional
import Isomorphism.Quartic.Window

/-!
# Independent reading of the public quartic claim

Expand the machine charge, row presentations and both answer branches.
Check the same program at the smaller price, in the polynomial window
and at the exceptional degrees. Inspect the conditional assembly separately.
-/

namespace GI.Verification.QuarticPublicAudit

open GI Filter Asymptotics

example : UniformQuarticGI ↔ ∃ (p : RAM.Program) (C a b : ℕ), 0 < C ∧
    ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (w : List Bool),
      (∀ v, (G.neighborSet v).ncard ≤ d) →
      (∀ v, (H.neighborSet v).ncard ≤ d) →
      (∃ r s : Fin n → List (Fin n),
        (∀ i, (r i).Nodup ∧ ∀ j, j ∈ r i ↔ G.Adj i j) ∧
        (∀ i, (s i).Nodup ∧ ∀ j, j ∈ s i ↔ H.Adj i j) ∧
        w = encodeInput r s) →
      ∃ (out : List Bool) (ans : Option (Equiv.Perm (Fin n))),
        (∃ (t : ℕ) (final : RAM.State),
          RAM.Halts ⟨[p], RAM.State.initial w⟩ t final ∧ final.reg 1 = out ∧
          w.length + t + out.length ≤ C * 2 ^ (a * d ^ 4) * (n + 2) ^ b) ∧
        (Codec.answer n).decode out = some ans ∧
        (match ans with
         | none => ¬ Nonempty (G ≃g H)
         | some f => ∀ i j, G.Adj i j ↔ H.Adj (f i) (f j)) := by
  have hc : ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (ans : Option (Equiv.Perm (Fin n))),
      Correct G H ans = (match ans with
         | none => ¬ Nonempty (G ≃g H)
         | some f => ∀ i j, G.Adj i j ↔ H.Adj (f i) (f j)) := by
    intro n G H ans
    cases ans <;> rfl
  unfold UniformQuarticGI Answers
  simp only [hc]
  rfl

example (C a b n : ℕ) :
    Budget C a b n 0 = QuarticBudget C (2 * a) b n 0 ∧
    QuarticBudget C (2 * a) b n 0 = C * (n + 2) ^ b ∧
    Budget C a b n 1 = QuarticBudget C (2 * a) b n 1 := by
  have h : loglogUp 1 = 2 := by decide
  simp [Budget, QuarticBudget, h, Nat.mul_comm a 2]

example (p : RAM.Program) (C a b : ℕ)
    (h : ∀ n d, OnOrder p n d (C * 2 ^ (a * d * loglogUp d) * (n + 2) ^ b)) :
    ∀ n d, OnOrder p n d (C * 2 ^ (2 * a * d ^ 4) * (n + 2) ^ b) :=
  Quartic.of_budget (p := p) (C := C) (a := a) (b := b) h

example (p : RAM.Program) (C a b : ℕ)
    (h : ∀ n d, OnOrder p n d (QuarticBudget C a b n d))
    (K n d : ℕ) (hd : d ^ 4 ≤ K * (1 + Nat.log 2 (n + 2)))
    (G H : SimpleGraph (Fin n)) (r s : Rows n)
    (hG : DegreeBound G d) (hH : DegreeBound H d) (hr : Presents r G) (hs : Presents s H) :
    ∃ ans, Correct G H ans ∧
      RAM.RunsIn p (encodeInput r s) ((Codec.answer n).put ans)
        (C * (n + 2) ^ (2 * (a * K) + b)) :=
  answers_iff.mp (Quartic.polynomial h K n d hd G H _ hG hH ⟨r, s, hr, hs, rfl⟩)

example (h : UniformQuarticGI) :
    ∃ (p : RAM.Program) (C : ℕ), 0 < C ∧
      (∀ n d, ∃ cost, OnOrder p n d cost) ∧
      ∀ D : ℕ → ℕ, (fun n => (D n : ℝ)) =O[atTop]
        (fun n => Real.logb 2 (n + 2 : ℝ) ^ (1 / 4 : ℝ)) →
        ∃ e : ℕ, ∀ᶠ n in atTop, OnOrder p n (D n) (C * (n + 2) ^ e) := by
  obtain ⟨p, C, _, _, hC, run, _, family⟩ := polynomial_window_of_uniform_quartic h
  exact ⟨p, C, hC, fun n d => ⟨_, run n d⟩, family⟩

#print axioms GI.quartic_iff_rows
#print axioms GI.uniform_quartic_iff_rows
#print axioms GI.Quartic.budget_mono
#print axioms GI.Quartic.budget_internal
#print axioms GI.Quartic.budget_add_constant
#print axioms GI.Quartic.iff_actual_rows
#print axioms GI.Quartic.loglog_le_cube
#print axioms GI.Quartic.degree_le
#print axioms GI.Quartic.budget_le
#print axioms GI.Quartic.of_budget
#print axioms GI.uniform_quartic_of_uniform
#print axioms GI.Quartic.budget_window
#print axioms GI.Quartic.eventually_degree
#print axioms GI.Quartic.polynomial
#print axioms GI.Quartic.polynomial_family
#print axioms GI.polynomial_window_of_uniform_quartic
#print axioms GI.Quartic.shortCut_bound
#print axioms GI.Quartic.uniform_of_shortCut

end GI.Verification.QuarticPublicAudit
