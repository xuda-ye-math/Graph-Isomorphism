import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import Isomorphism.First.Caller.Orbit.Levels
import Isomorphism.First.Caller.Layer.Actual
import Isomorphism.First.Caller.Stage.Program

/-!
# Registered graph isomorphism with a single layer-cell operand

The graph wrapper, orbit traversal, least pair closure, quotient action
and ordered matrix traversal all have fixed programs. The finite table
operand resolves one ordered pair in one layer.
-/

noncomputable section

namespace GI

open GI.Faithful GI.Tables GI.Graph.FirstPlans GI.GraphCost GI.Graph.Rooted
open GI.Graph.FirstPlans.Alternative.Candidate.Source

def cellBlock (cell : RAM.Block) :=
  Frame.Layers.hierarchy 40 (RAM.First.Stage.program 40 RAM.First.Stage.extract cell)

def cellProgram (k : ℕ) (cell large : RAM.Block) : RAM.Program :=
  levelsProgram k (cellBlock cell) large

variable (c : Ordinary.Rules) (r : Rates) (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Exact.Registered c d hd (h.aut (d := d)).order)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)
    {k : ℕ} (hk : 45 ≤ k)
    (X : Frame.Layers.Cell 40 k (frameServices r h))
    (S : Algorithm k (registeredStrategy c r h ordinary correct priced))

def cellLevels : Frame.Orbits.Levels 40 k (frameServices r h) :=
  Frame.Layers.ofStage (Frame.Layers.stage X)

theorem cellLevels_code : (cellLevels r h X).code = cellBlock X.code := by
  rw [cellLevels,Frame.Layers.stage_code,Frame.Layers.stage_program,cellBlock]

theorem cellProgram_bound :
    let K := levelsKernel r h hk (cellLevels r h X)
    let I := Frame.Kernel.service (M := registeredStrategy c r h ordinary correct priced)
      K.actual le_rfl S.expansion r.operation
    let C := combinedC (4865+coefficient (deg := 40) le_rfl) I.C I.b *
      2^(I.a*5*loglogUp 5) + 9
    let t := combinedExponent (max 8 (exponent (deg := 40) le_rfl+2)) I.b
    ∀ n d (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      GI.Answers (cellProgram k X.code S.code)
        G H input (Budget C I.a t n d) :=
  by
    unfold cellProgram
    rw [← cellLevels_code r h X]
    exact levelsProgram_bound c r h ordinary correct priced hk (cellLevels r h X) S

include hk X S in
theorem main_of_models_and_cells : UniformGI :=
  main_of_models_and_levels c r h ordinary correct priced hk (cellLevels r h X) S

end GI
