import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import Isomorphism.First.Alternative.Promoted.Levels
import Isomorphism.First.Caller.Layer.Registered

/-!
# Exact promoted strategy with one layer-cell block

The cell routine only resolves a single ordered pair. The compiled
layer and orbit traversals remain unchanged.
-/

noncomputable section

namespace GI

open GI.Faithful GI.Tables GI.Graph.FirstPlans GI.GraphCost GI.Graph.Rooted
open GI.Graph.FirstPlans.Alternative.Promoted

def promotedCellProgram (k : ℕ) (cell : RAM.Block) (cut : RAM.Program)
    (body : RAM.Block) : RAM.Program :=
  promotedLevelsProgram k (cellBlock cell) cut body

variable (c : Ordinary.Rules) (r : Rates) (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Exact.Registered c d hd (h.aut (d := d)).order)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)
    {k : ℕ} (hk : 45 ≤ k)
    (X : Frame.Layers.Cell 40 k (frameServices r h))
    {pick : TerminalSelector} (P : Partitioner k pick)
    (R : Continuation k (registered c r h ordinary correct priced pick))

theorem promotedCellProgram_bound :
    let K := levelsKernel r h hk (cellLevels r h X)
    let B := registered c r h ordinary correct priced pick
    let I := Frame.Kernel.service (M := B.strategy) K.actual le_rfl
      (algorithm P R).expansion r.operation
    let C := combinedC (4865+coefficient (deg := 40) le_rfl) I.C I.b *
      2^(I.a*5*loglogUp 5) + 9
    let t := combinedExponent (max 8 (exponent (deg := 40) le_rfl+2)) I.b
    ∀ n d (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      GI.Answers (promotedCellProgram k X.code P.code R.code)
        G H input (Budget C I.a t n d) := by
  unfold promotedCellProgram
  rw [← cellLevels_code r h X]
  exact promotedLevelsProgram_bound c r h ordinary correct priced hk
    (cellLevels r h X) P R

include hk X P R in
theorem main_of_models_and_promotedCells : UniformGI :=
  main_of_models_and_promotedLevels c r h ordinary correct priced hk (cellLevels r h X) P R

end GI
