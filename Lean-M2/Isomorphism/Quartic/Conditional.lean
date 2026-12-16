import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import Isomorphism.Quartic.Budget
import Isomorphism.First.Alternative.Short.Source.Registered

/-!
# Conditional shortcut through the existing short-request assembly

This route retains the classification, registered ordinary calculation,
its correctness and price, and all four machine blocks of that assembly.
The independent quartic graph reduction does not invoke this shortcut.
-/

namespace GI.Quartic

open GI.Faithful GI.Tables GI.Graph.FirstPlans GI.GraphCost GI.Graph.Rooted
open GI.Graph.FirstPlans.Alternative.Promoted
open GI.Graph.FirstPlans.Frame.Layers
open GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian

variable (c : Ordinary.Rules) (r : Rates) (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Exact.Registered c d hd (h.aut (d := d)).order)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)
    {k : ℕ} (hk : 65 ≤ k)
    (Y : Primitive.AffineBlock 40 k r (modelAut h))
    (Z : JointBlock 40 k r (modelAut h))
    (F : CutBlock k (registered c r h ordinary correct priced prefixSelector))
    (S : SecondBlock k (registered c r h ordinary correct priced prefixSelector))

/-- The original block codes run unchanged, with the degree coefficient doubled. -/
theorem shortCut_bound :
    let X := Primitive.adjusted finderRoutine Y (directBlock Z)
    let K := levelsKernel r h (le_trans (by decide : 45 ≤ 65) hk)
      (cellLevels r h (primitiveCell r h hk X.residual))
    let B := registered c r h ordinary correct priced prefixSelector
    let I := Frame.Kernel.service (M := B.strategy) K.actual le_rfl
      (algorithm (producer k canonicalLabels) (combine F.first S)).expansion r.operation
    let C := combinedC (4865+coefficient (deg := 40) le_rfl) I.C I.b *
      2^(I.a*5*loglogUp 5) + 9
    let t := combinedExponent (max 8 (exponent (deg := 40) le_rfl+2)) I.b
    ∀ n d (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      GI.Answers (shortCutProgram k Y.code Z.code F.code S.code)
        G H input (QuarticBudget C (2 * I.a) t n d) :=
  of_budget (shortCutProgram_bound c r h ordinary correct priced hk Y Z F S)

include hk Y Z F S in
theorem uniform_of_shortCut : UniformQuarticGI := by
  refine ⟨shortCutProgram k Y.code Z.code F.code S.code, _, _, _, ?_,
    shortCut_bound c r h ordinary correct priced hk Y Z F S⟩
  exact Nat.succ_pos _

end GI.Quartic
