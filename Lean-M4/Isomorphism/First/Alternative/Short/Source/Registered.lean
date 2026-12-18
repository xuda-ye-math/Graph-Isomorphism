import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import Isomorphism.First.Alternative.Short.Source.Compile
import Isomorphism.First.Alternative.Ordinary.Primitive
import Isomorphism.First.Caller.Image.Result
import Isomorphism.First.Caller.Direct.Program

/-!
# The canonical graph program with short requests on the first pass

The primary normal-factor search, joint-action preparation and short
conversion are fixed. The cut only emits its original two-packet
questions. The whole branch receives a fully registered single-slot
presentation.
-/

noncomputable section
namespace GI

open GI.Faithful GI.Tables GI.Graph.FirstPlans GI.GraphCost GI.Graph.Rooted
open GI.Graph.FirstPlans.Alternative.Promoted
open GI.Graph.FirstPlans.Frame.Layers
open GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian

def shortCutProgram (k : ℕ) (affine joint cut second : RAM.Block) : RAM.Program :=
  ordinaryBranchProgram k finderRoutine affine (program 40 factorRoutine joint)
    (CutBlock.compile k cut) second

variable (c : Ordinary.Rules) (r : Rates) (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Exact.Registered c d hd (h.aut (d := d)).order)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)
    {k : ℕ} (hk : 65 ≤ k)
    (Y : Primitive.AffineBlock 40 k r (modelAut h))
    (Z : JointBlock 40 k r (modelAut h))
    (F : CutBlock k (registered c r h ordinary correct priced prefixSelector))
    (S : SecondBlock k (registered c r h ordinary correct priced prefixSelector))

theorem shortCutProgram_bound :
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
        G H input (Budget C I.a t n d) := by
  unfold shortCutProgram
  rw [← directBlock_code Z,← F.first_code]
  exact ordinaryBranchProgram_bound c r h ordinary correct priced hk finderRoutine Y
    (directBlock Z) F.first S

include hk Y Z F S in
theorem main_of_models_and_shortCut : UniformGI :=
  main_of_models_and_ordinaryBranches c r h ordinary correct priced hk finderRoutine Y
    (directBlock Z) F.first S

end GI
