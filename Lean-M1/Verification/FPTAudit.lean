import GIModel.FPTOfQuartic

/-!
# Independent expansion of the fixed-parameter target

Read the input rows, the two answer cases and the execution charge
literally. The last theorem translates a stronger specification. It does
not assume the existence of any graph algorithm at file scope.
-/

namespace GI.Verification.FPT

theorem explicit :
    UniformFPTGI ↔
    ∃ (p : RAM.Program) (f : ℕ → ℕ) (c : ℕ), Computable f ∧ (∀ d, 0 < f d) ∧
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
              f d * (n + 2) ^ c := by
  have hc : ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (ans : Option (Equiv.Perm (Fin n))),
      Correct G H ans = (match ans with
         | none => ¬ Nonempty (G ≃g H)
         | some σ => ∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j)) := by
    intro n G H ans
    cases ans <;> rfl
  rw [uniform_fpt_iff_rows]
  simp only [hc]
  rfl

theorem ofQuartic (old : UniformQuarticGI) : UniformFPTGI := old.fpt

#print axioms GI.UniformQuarticGI.fpt
#print axioms GI.uniform_fpt_iff_rows
#print axioms GI.uniform_fpt_of_internal
#print axioms GI.Verification.FPT.explicit
#print axioms GI.Verification.FPT.ofQuartic

end GI.Verification.FPT
