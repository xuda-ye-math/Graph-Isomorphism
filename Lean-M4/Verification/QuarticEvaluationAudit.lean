import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Evaluation

/-!
# Evaluations over the prime field, from kernels to local lines

Neither local entry interface requires an extra choice of matrices,
a basis for an annihilator, nor a supplementary prime-field module.
-/

noncomputable section

namespace GI.Verify.QuarticEvaluation

open GI.Vector.Affine GI.Vector.Affine.Frame.Coordinate

open GI.FiniteAlgebra GI.Position.Batches GI.Position.Batches.Mixed Module
open scoped GI.Position.Batches.Evaluation

variable {p d ℓ k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : Chart N} {i : Fin C.count}
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {X G ι : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]
    {A : C.Action i F V} {Y : Layout G X ι}
    (D : A.Formal ⊤ Y ℓ) [DecidableEq P] [DecidableEq G] [Finite G]
    [Algebra (ZMod p) F] (e : Basis (Fin k) (ZMod p) F)
    (hl : 0 < ℓ) (hd : d.factorial ≤ 2^ℓ)

#check Evaluation.kernel_image
#check Evaluation.mixed_iff
#check Evaluation.mixed_preimage
#check Evaluation.end_mixed
#check Chart.Action.Formal.evaluationPreimage

example (hg : GammaHat d N.G) (v w : V) :
    Dispatch.Result (A.lines v w) 0 (localRequestBound (Fintype.card X) ℓ) :=
  D.evaluationLocalLines e hl hd hg v w

example (h : D.Respects) (v w : V) :
    Dispatch.Result (A.lines v w) 0 (localRequestBound (Fintype.card X) ℓ) :=
  D.evaluationRelativeLines e hl hd h v w

example [DecidableEq F] [Finite F] (hg : GammaHat d N.G) (x : N.VectorPair) :
    C.Local x i (localRequestBound (Fintype.card X) ℓ + D.n + (k+1)^30) :=
  D.evaluationLocalEntry e hl hd hg x

example [DecidableEq F] [Finite F] (h : D.Respects) (x : N.VectorPair) :
    C.Local x i (localRequestBound (Fintype.card X) ℓ + D.n + (k+1)^30) :=
  D.evaluationRelativeEntry e hl hd h x

#print axioms Evaluation.mixed_preimage
#print axioms Evaluation.end_separates
#print axioms Evaluation.end_mixed
#print axioms Evaluation.end_commutes
#print axioms Evaluation.ordered
#print axioms Chart.Action.Formal.evaluationPreimage
#print axioms Chart.Action.Formal.evaluationLocalLines
#print axioms Chart.Action.Formal.evaluationRelativeLines
#print axioms Chart.Action.Formal.evaluationLocalEntry
#print axioms Chart.Action.Formal.evaluationRelativeEntry

end GI.Verify.QuarticEvaluation

