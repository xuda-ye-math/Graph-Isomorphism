import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import Isomorphism.First.Alternative.Kernel.Selector
import Isomorphism.First.Alternative.Promoted.Cells

/-!
# Cell endpoint with the kernel computation discharged

The large-entry prefix takes only the owner-label formula. The code
for the kernel, promotion, and installed register is fixed. All cost
exponents are uniform over the degree bound and the size of the graphs.
-/

noncomputable section

namespace GI

open GI.Faithful GI.Tables GI.Graph.FirstPlans GI.GraphCost GI.Graph.Rooted
open GI.Graph.FirstPlans.Alternative.Promoted

def prefixCellProgram (k : ℕ) (cell : RAM.Block) (labels : LabelFormula)
    (body : RAM.Block) : RAM.Program :=
  promotedCellProgram k cell (producer k labels).code body

variable (c : Ordinary.Rules) (r : Rates) (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Exact.Registered c d hd (h.aut (d := d)).order)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)
    {k : ℕ} (hk : 45 ≤ k)
    (X : Frame.Layers.Cell 40 k (frameServices r h))
    (labels : LabelFormula)
    (R : Continuation k (registered c r h ordinary correct priced prefixSelector))

theorem prefixCellProgram_bound :
    let K := levelsKernel r h hk (cellLevels r h X)
    let B := registered c r h ordinary correct priced prefixSelector
    let I := Frame.Kernel.service (M := B.strategy) K.actual le_rfl
      (algorithm (producer k labels) R).expansion r.operation
    let C := combinedC (4865+coefficient (deg := 40) le_rfl) I.C I.b *
      2^(I.a*5*loglogUp 5) + 9
    let t := combinedExponent (max 8 (exponent (deg := 40) le_rfl+2)) I.b
    ∀ n d (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      GI.Answers (prefixCellProgram k X.code labels R.code)
        G H input (Budget C I.a t n d) :=
  promotedCellProgram_bound c r h ordinary correct priced hk X (producer k labels) R

include hk X labels R in
theorem main_of_models_and_prefixCells : UniformGI :=
  main_of_models_and_promotedCells c r h ordinary correct priced hk X (producer k labels) R

end GI
