import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import Isomorphism.First.Alternative.Kernel.Adjusted
import Isomorphism.First.Alternative.Labels.Key

/-!
# Canonical partitioning before the two ordinary calls

The owner key is now computed from the original faithful payload.
The graph program has only two block arguments, the adjusted primitive
operation and the ordinary continuation.
-/

noncomputable section
namespace GI.Graph.FirstPlans.Alternative.Promoted

theorem canonicalLabels : LabelFormula :=
  RAM.FrameTable.Promotion.labels (d := Sample.d) (x := Sample.x)
    Sample.hd Sample.hs (RAM.First.Restrict.input Sample.payload)

end GI.Graph.FirstPlans.Alternative.Promoted

namespace GI

open GI.Faithful GI.Tables GI.Graph.FirstPlans GI.GraphCost GI.Graph.Rooted
open GI.Graph.FirstPlans.Alternative.Promoted

def canonicalProgram (k : ℕ) (primitive body : RAM.Block) : RAM.Program :=
  prefixAdjustedProgram k primitive canonicalLabels body

variable (c : Ordinary.Rules) (r : Rates) (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Exact.Registered c d hd (h.aut (d := d)).order)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)
    {k : ℕ} (hk : 65 ≤ k)
    (X : Frame.Layers.AdjustedBlock 40 k (frameServices r h))
    (R : Continuation k (registered c r h ordinary correct priced prefixSelector))

theorem canonicalProgram_bound :
    let K := levelsKernel r h (le_trans (by decide : 45 ≤ 65) hk)
      (cellLevels r h (primitiveCell r h hk X.residual))
    let B := registered c r h ordinary correct priced prefixSelector
    let I := Frame.Kernel.service (M := B.strategy) K.actual le_rfl
      (algorithm (producer k canonicalLabels) R).expansion r.operation
    let C := combinedC (4865+coefficient (deg := 40) le_rfl) I.C I.b *
      2^(I.a*5*loglogUp 5) + 9
    let t := combinedExponent (max 8 (exponent (deg := 40) le_rfl+2)) I.b
    ∀ n d (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      GI.Answers (canonicalProgram k X.code R.code) G H input (Budget C I.a t n d) :=
  prefixAdjustedProgram_bound c r h ordinary correct priced hk X canonicalLabels R

include hk X R in
theorem main_of_models_and_canonical : UniformGI :=
  main_of_models_and_prefixAdjusted c r h ordinary correct priced hk X canonicalLabels R

end GI
