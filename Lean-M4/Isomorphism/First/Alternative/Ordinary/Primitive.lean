import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import Isomorphism.First.Alternative.Ordinary.Registered
import Isomorphism.First.Caller.Primitive.Program

/-!
# A uniform graph algorithm from the primitive branches and ordinary passes

The caller selects the affine or noncommutative branch on the actual
adjusted primitive packet. The intersection subroutine prepares its
own canonical partition, both exact frame packets and every transition
between the two independent ordinary passes.
-/

noncomputable section
namespace GI

open GI.Faithful GI.Tables GI.Graph.FirstPlans GI.GraphCost GI.Graph.Rooted
open GI.Graph.FirstPlans.Alternative.Promoted
open GI.Graph.FirstPlans.Frame.Layers

theorem modelAut (h : GI.CFSG.Factors) : Primitive.AutFamily modelExponent :=
  fun d _ => h.aut (d := d)

def ordinaryBranchProgram (k : ℕ) (J : FinderRoutine)
    (affine direct first second : RAM.Block) : RAM.Program :=
  ordinaryProgram k (Primitive.program 40 J affine direct) first second

variable (c : Ordinary.Rules) (r : Rates) (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Exact.Registered c d hd (h.aut (d := d)).order)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)
    {k : ℕ} (hk : 65 ≤ k)
    (J : FinderRoutine)
    (Y : Primitive.AffineBlock 40 k r (modelAut h))
    (Z : Primitive.DirectBlock 40 k r (modelAut h))
    (F : FirstBlock k (registered c r h ordinary correct priced prefixSelector))
    (S : SecondBlock k (registered c r h ordinary correct priced prefixSelector))

theorem ordinaryBranchProgram_bound :
    let X := Primitive.adjusted J Y Z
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
      GI.Answers (ordinaryBranchProgram k J Y.code Z.code F.code S.code)
        G H input (Budget C I.a t n d) := by
  unfold ordinaryBranchProgram
  rw [← Primitive.adjusted_code J Y Z]
  exact ordinaryProgram_bound c r h ordinary correct priced hk (Primitive.adjusted J Y Z) F S

include hk J Y Z F S in
theorem main_of_models_and_ordinaryBranches : UniformGI :=
  main_of_models_and_ordinaryBlocks c r h ordinary correct priced hk (Primitive.adjusted J Y Z) F S

end GI
