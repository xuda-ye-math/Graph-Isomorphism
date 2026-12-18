import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import Isomorphism.First.Alternative.Ordinary.Canonical
import Isomorphism.First.Alternative.Ordinary.Compose

/-!
# A graph bound from independently realized ordinary blocks

All entry and return conversions at the boundary of the two passes
are fixed code. The branch proofs use the lifted replies, while the
machine only sees the numbered encodings.
-/

noncomputable section
namespace GI

open GI.Faithful GI.Tables GI.Graph.FirstPlans GI.GraphCost GI.Graph.Rooted
open GI.Graph.FirstPlans.Alternative.Promoted

def ordinaryProgram (k : ℕ) (primitive first second : RAM.Block) : RAM.Program :=
  canonicalProgram k primitive (pairCode first second)

variable (c : Ordinary.Rules) (r : Rates) (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Exact.Registered c d hd (h.aut (d := d)).order)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)
    {k : ℕ} (hk : 65 ≤ k)
    (X : Frame.Layers.AdjustedBlock 40 k (frameServices r h))
    (F : FirstBlock k (registered c r h ordinary correct priced prefixSelector))
    (S : SecondBlock k (registered c r h ordinary correct priced prefixSelector))

theorem ordinaryProgram_bound :
    let K := levelsKernel r h (le_trans (by decide : 45 ≤ 65) hk)
      (cellLevels r h (primitiveCell r h hk X.residual))
    let B := registered c r h ordinary correct priced prefixSelector
    let I := Frame.Kernel.service (M := B.strategy) K.actual le_rfl
      (algorithm (producer k canonicalLabels) (combine F S)).expansion r.operation
    let C := combinedC (4865+coefficient (deg := 40) le_rfl) I.C I.b *
      2^(I.a*5*loglogUp 5) + 9
    let t := combinedExponent (max 8 (exponent (deg := 40) le_rfl+2)) I.b
    ∀ n d (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      GI.Answers (ordinaryProgram k X.code F.code S.code) G H input (Budget C I.a t n d) :=
  canonicalProgram_bound c r h ordinary correct priced hk X (combine F S)

include hk X F S in
theorem main_of_models_and_ordinaryBlocks : UniformGI :=
  main_of_models_and_canonical c r h ordinary correct priced hk X (combine F S)

end GI
