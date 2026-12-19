import Isomorphism.SingleExponential.OfCFSG

set_option autoImplicit false

namespace GI.IndependentH
open GI.EnumerationEvaluator

-- Manually restated acceptance statement from PLAN-M4 §1.
theorem exactPlan (h : GI.CFSG) :
    ∃ (p : RAM.Program) (a b : ℕ),
      (∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        Answers p G H input (2 ^ (a * d) * (n + 2) ^ b)) ∧
      (∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (r s : Fin n → List (Fin n)),
        (∀ i, (r i).Nodup ∧ ∀ j, j ∈ r i ↔ G.Adj i j) →
        (∀ i, (s i).Nodup ∧ ∀ j, j ∈ s i ↔ H.Adj i j) →
        let w := wire r s
        let d := max (Finset.univ.sup fun i => (r i).length)
                     (Finset.univ.sup fun i => (s i).length)
        let limit := 2 ^ (a * d) * (n + 2) ^ b
        ∃ c final, RAM.run limit
            ⟨[p], ⟨fun i => if i = 0 then w else [], fun _ => false⟩⟩ =
            some (c, final) ∧
          w.length + c + (final.reg 1).length ≤ limit ∧
          ((final.reg 1 = [false] ∧ ∀ σ : Equiv.Perm (Fin n),
              ¬ (∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j))) ∨
            ∃ σ : Equiv.Perm (Fin n),
              final.reg 1 = true :: labels (List.ofFn σ) ∧
              ∀ i j, G.Adj i j ↔ H.Adj (σ i) (σ j))) :=
  GI.single_exponential_joint_of_cfsg h

open Lean in
run_cmd do
  let a ← getConstInfo ``GI.single_exponential_joint_of_cfsg
  let b ← getConstInfo ``GI.IndependentH.exactPlan
  unless a.type == b.type && a.levelParams == b.levelParams do
    throwError "Mismatch with standalone type"
  logInfo "Independent PLAN-M4 statement and exported statement have identical Lean types."

-- No classification is needed to obtain valid inputs for every graph pair.
theorem allInputs {n : ℕ} (G H : SimpleGraph (Fin n)) :
    ∃ r s : Fin n → List (Fin n), Presents r G ∧ Presents s H ∧
        GraphEncoding G H (wire r s) ∧
        ∀ d, actualDegree r s ≤ d → DegreeBound G d ∧ DegreeBound H d := by
  obtain ⟨r,hr⟩ := exists_presentation G
  obtain ⟨s,hs⟩ := exists_presentation H
  exact ⟨r,s,hr,hs,⟨r,s,hr,hs,wire_eq r s⟩,fun d => (actualDegree_le_iff hr hs d).mp⟩

-- One program produces the positive empty witness on the order-zero wire,
-- and the single false bit on an incompatible pair of order two.
theorem bothOutcomes (h : GI.CFSG) :
    ∃ p : RAM.Program,
      (∃ fuel c final, RAM.run fuel ⟨[p], RAM.State.initial [false,false,false]⟩ =
         some (c,final) ∧ 3 + c + 2 ≤ fuel ∧ final.reg 1 = [true,false]) ∧
      (∃ w fuel c final, GraphEncoding (⊤ : SimpleGraph (Fin 2)) ⊥ w ∧
        RAM.run fuel ⟨[p], RAM.State.initial w⟩ = some (c,final) ∧
        w.length + c + 1 ≤ fuel ∧ final.reg 1 = [false]) := by
  obtain ⟨p,a,b,_,runs⟩ := exactPlan h
  refine ⟨p,?_,?_⟩
  · let empty : Rows 0 := fun _ => []
    have ok : Presents empty ⊥ := fun i => Fin.elim0 i
    obtain ⟨c,f,run,price,out⟩ := runs 0 ⊥ ⊥ empty empty ok ok
    have w : wire empty empty = [false,false,false] := by rw [wire_eq]; rfl
    have ans : f.reg 1 = [true,false] := by
      rcases out with ⟨_,no⟩ | ⟨σ,e,_⟩
      · exact (no (Equiv.refl _) (fun i => Fin.elim0 i)).elim
      · simpa [labels,field] using e
    rw [w,ans] at price
    exact ⟨_,c,f,run,price,ans⟩
  · obtain ⟨r,s,hr,hs,hw,_⟩ := allInputs (⊤ : SimpleGraph (Fin 2)) ⊥
    obtain ⟨c,f,run,price,out⟩ := runs 2 ⊤ ⊥ r s hr hs
    have ans : f.reg 1 = [false] := by
      rcases out with ⟨no,_⟩ | ⟨σ,_,yes⟩
      · exact no
      · exact ((SimpleGraph.bot_adj _ _).mp ((yes 0 1).mp
          ((SimpleGraph.top_adj _ _).mpr (by decide)))).elim
    rw [ans] at price
    exact ⟨_,_,c,f,hw,run,price,ans⟩

-- Also compose independently from the final pair of renderer proofs.
theorem recomposed (h : GI.CFSG) : GI.UniformSingleExponentialGI :=
  GI.SingleExponential.of_pencils
    (c := GI.SingleExponential.batchRate) (by decide)
    _ _ (GI.RAM.Auxiliary.SingleExponential.Components.Part.pencils_renders le_rfl)
    GI.RAM.Auxiliary.SingleExponential.Components.Arrows.pencilRead h

#check @GI.single_exponential_joint_of_cfsg
#print GI.CFSG
#print GI.single_exponential_of_cfsg
#print GI.single_exponential_of_factors
#print GI.SingleExponential.installedEngine
#print GI.SingleExponential.installedSolver
#print axioms GI.CFSG
#print axioms GI.CFSG.factors
#print axioms GI.single_exponential_joint_of_cfsg
#print axioms GI.single_exponential_of_cfsg
#print axioms GI.single_exponential_run_of_cfsg
#print axioms GI.single_exponential_explicit_of_cfsg
#print axioms GI.single_exponential_regression_of_cfsg
#print axioms GI.SingleExponential.installedEngine_renders
#print axioms GI.SingleExponential.installedSolver_physical
#print axioms GI.RAM.Auxiliary.SingleExponential.Components.Part.pencils_renders
#print axioms GI.RAM.Auxiliary.SingleExponential.Components.Arrows.pencilRead
#print axioms GI.RAM.Auxiliary.SingleExponential.Components.Part.SemisimpleCase.delivered_finish
#print axioms GI.RAM.Auxiliary.SingleExponential.Components.Part.movingDelivered
#print axioms GI.SingleExponentialEvaluator.pointwise_iff
#print axioms exactPlan
#print axioms allInputs
#print axioms bothOutcomes
#print axioms recomposed
end GI.IndependentH
