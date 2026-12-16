import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import Isomorphism.First.Caller.Layer.Registered
import Isomorphism.First.Caller.Dispatch.Actual

/-!
# Registered graph isomorphism at the image overflow interface

The table operand is now used only when the source children are
primitive, their number exceeds the degree and the actual bounded
image scan has overflowed. The bit program includes all other paths.
-/

noncomputable section

namespace GI

open GI.Faithful GI.Tables GI.Graph.FirstPlans GI.GraphCost GI.Graph.Rooted
open GI.Graph.FirstPlans.Alternative.Candidate.Source

def primitiveProgram (k : ℕ) (primitive large : RAM.Block) : RAM.Program :=
  cellProgram k (Frame.Layers.dispatch 40 10 primitive) large

variable (c : Ordinary.Rules) (r : Rates) (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Exact.Registered c d hd (h.aut (d := d)).order)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)
    {k : ℕ} (hk : 65 ≤ k)
    (X : Frame.Layers.ResidualBlock 40 k (frameServices r h))
    (S : Algorithm k (registeredStrategy c r h ordinary correct priced))

def primitiveCell : Frame.Layers.Cell 40 k (frameServices r h) :=
  Frame.Layers.fromResidual hk (fun _ hd => Fixed.Prefix.service_correct r hd h.aut) X

theorem primitiveCell_code :
    (primitiveCell r h hk X).code = Frame.Layers.dispatch 40 10 X.code := rfl

theorem primitiveProgram_bound :
    let K := levelsKernel r h (le_trans (by decide : 45 ≤ 65) hk)
      (cellLevels r h (primitiveCell r h hk X))
    let I := Frame.Kernel.service (M := registeredStrategy c r h ordinary correct priced)
      K.actual le_rfl S.expansion r.operation
    let C := combinedC (4865+coefficient (deg := 40) le_rfl) I.C I.b *
      2^(I.a*5*loglogUp 5) + 9
    let t := combinedExponent (max 8 (exponent (deg := 40) le_rfl+2)) I.b
    ∀ n d (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      GI.Answers (primitiveProgram k X.code S.code)
        G H input (Budget C I.a t n d) :=
  by
    unfold primitiveProgram
    rw [← primitiveCell_code r h hk X]
    exact cellProgram_bound c r h ordinary correct priced
      (le_trans (by decide : 45 ≤ 65) hk) (primitiveCell r h hk X) S

include hk X S in
theorem main_of_models_and_primitive : UniformGI :=
  main_of_models_and_cells c r h ordinary correct priced
    (le_trans (by decide : 45 ≤ 65) hk) (primitiveCell r h hk X) S

end GI
