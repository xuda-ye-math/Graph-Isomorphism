import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import Isomorphism.First.Alternative.Kernel.Cells
import Isomorphism.First.Caller.Dispatch.Registered

/-!
# Prefix kernels with the primitive-overflow table operand

The bound applies to one public finite program. The scan, dispatch,
table reduction, terminal kernel and complete promotion are supplied
by previously verified programs.
-/

noncomputable section
namespace GI

open GI.Faithful GI.Tables GI.Graph.FirstPlans GI.GraphCost GI.Graph.Rooted
open GI.Graph.FirstPlans.Alternative.Promoted

def prefixPrimitiveProgram (k : ℕ) (primitive : RAM.Block) (labels : LabelFormula)
    (body : RAM.Block) : RAM.Program :=
  prefixCellProgram k (Frame.Layers.dispatch 40 10 primitive) labels body

variable (c : Ordinary.Rules) (r : Rates) (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Exact.Registered c d hd (h.aut (d := d)).order)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)
    {k : ℕ} (hk : 65 ≤ k)
    (X : Frame.Layers.ResidualBlock 40 k (frameServices r h))
    (labels : LabelFormula)
    (R : Continuation k (registered c r h ordinary correct priced prefixSelector))

theorem prefixPrimitiveProgram_bound :
    let K := levelsKernel r h (le_trans (by decide : 45 ≤ 65) hk)
      (cellLevels r h (primitiveCell r h hk X))
    let B := registered c r h ordinary correct priced prefixSelector
    let I := Frame.Kernel.service (M := B.strategy) K.actual le_rfl
      (algorithm (producer k labels) R).expansion r.operation
    let C := combinedC (4865+coefficient (deg := 40) le_rfl) I.C I.b *
      2^(I.a*5*loglogUp 5) + 9
    let t := combinedExponent (max 8 (exponent (deg := 40) le_rfl+2)) I.b
    ∀ n d (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      GI.Answers (prefixPrimitiveProgram k X.code labels R.code)
        G H input (Budget C I.a t n d) := by
  unfold prefixPrimitiveProgram
  rw [← primitiveCell_code r h hk X]
  exact prefixCellProgram_bound c r h ordinary correct priced
    (le_trans (by decide : 45 ≤ 65) hk) (primitiveCell r h hk X) labels R

include hk X labels R in
theorem main_of_models_and_prefixPrimitive : UniformGI :=
  main_of_models_and_prefixCells c r h ordinary correct priced
    (le_trans (by decide : 45 ≤ 65) hk) (primitiveCell r h hk X) labels R

end GI
