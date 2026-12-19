import Isomorphism.SingleExponential.OfCFSG

/-!
# Nonvacuity of the graph interface

These are proof obligations on the very program that meets the degree
bound. The examples assert exact output words without choosing a specific
bound on the exponents or running an extracted executable.
-/

set_option autoImplicit false

namespace GI.Verification.SingleExponentialInstances

open EnumerationEvaluator

-- No classification is needed to obtain valid inputs for every graph pair.
theorem allInputs {n : ℕ} (G H : SimpleGraph (Fin n)) :
    ∃ r s : Fin n → List (Fin n), Presents r G ∧ Presents s H ∧
        GraphEncoding G H (wire r s) ∧
        ∀ d, actualDegree r s ≤ d → DegreeBound G d ∧ DegreeBound H d := by
  obtain ⟨r, hr⟩ := exists_presentation G
  obtain ⟨s, hs⟩ := exists_presentation H
  exact ⟨r, s, hr, hs, ⟨r, s, hr, hs, wire_eq r s⟩, fun d => (actualDegree_le_iff hr hs d).mp⟩

-- One program produces the positive empty witness on the order-zero wire,
-- and the single false bit on an incompatible pair of order two.
theorem bothOutcomes (h : GI.CFSG) :
    ∃ (p : RAM.Program) (a b : ℕ),
      (∀ n d, OnOrder p n d (2 ^ (a * d) * (n + 2) ^ b)) ∧
      (∃ fuel c final, RAM.run fuel ⟨[p], RAM.State.initial [false, false, false]⟩ =
         some (c, final) ∧ 3 + c + 2 ≤ fuel ∧ final.reg 1 = [true, false]) ∧
      (∃ w fuel c final, GraphEncoding (⊤ : SimpleGraph (Fin 2)) ⊥ w ∧
        RAM.run fuel ⟨[p], RAM.State.initial w⟩ = some (c, final) ∧
        w.length + c + 1 ≤ fuel ∧ final.reg 1 = [false]) := by
  obtain ⟨p, a, b, bound, runs⟩ := single_exponential_joint_of_cfsg h
  refine ⟨p, a, b, bound, ?_, ?_⟩
  · let empty : Rows 0 := fun _ => []
    have ok : Presents empty ⊥ := fun i => Fin.elim0 i
    obtain ⟨c, f, run, price, out⟩ := runs 0 ⊥ ⊥ empty empty ok ok
    have w : wire empty empty = [false, false, false] := by rw [wire_eq]; rfl
    have ans : f.reg 1 = [true, false] := by
      rcases out with ⟨_, no⟩ | ⟨σ, e, _⟩
      · exact (no (Equiv.refl _) (fun i => Fin.elim0 i)).elim
      · simpa [labels, field] using e
    rw [w, ans] at price
    exact ⟨_, c, f, run, price, ans⟩
  · obtain ⟨r, s, hr, hs, hw, _⟩ := allInputs (⊤ : SimpleGraph (Fin 2)) ⊥
    obtain ⟨c, f, run, price, out⟩ := runs 2 ⊤ ⊥ r s hr hs
    have ans : f.reg 1 = [false] := by
      rcases out with ⟨no, _⟩ | ⟨σ, _, yes⟩
      · exact no
      · exact ((SimpleGraph.bot_adj _ _).mp ((yes 0 1).mp
          ((SimpleGraph.top_adj _ _).mpr (by decide)))).elim
    rw [ans] at price
    exact ⟨_, _, c, f, hw, run, price, ans⟩

-- Also compose independently from the final pair of renderer proofs.
theorem recomposed (h : GI.CFSG) : GI.UniformSingleExponentialGI :=
  GI.SingleExponential.of_pencils
    (c := GI.SingleExponential.batchRate) (by decide)
    _ _ (GI.RAM.Auxiliary.SingleExponential.Components.Part.pencils_renders le_rfl)
    GI.RAM.Auxiliary.SingleExponential.Components.Arrows.pencilRead h

#print axioms allInputs
#print axioms bothOutcomes
#print axioms recomposed

end GI.Verification.SingleExponentialInstances
