import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import Isomorphism.First.Alternative.Promoted.Registered
import Isomorphism.First.Alternative.Promoted.Source
import Isomorphism.First.Alternative.Promoted.Blocks
import Isomorphism.First.Caller.Orbit.Levels

/-!
# The unrestricted strategy at the orbit hierarchy interface

The public program uses the verified orbit sweep, all fixed first
table adapters and the same window solver for small calls. The only
large-entry operands are a partition routine and the continuation
on the promoted ordinary problem.
-/

noncomputable section

namespace GI

open GI.Faithful GI.Tables GI.Graph.FirstPlans GI.GraphCost GI.Graph.Rooted
open GI.Graph.FirstPlans.Alternative.Promoted

def promotedLevelsProgram (k : ℕ) (levels : RAM.Block) (cut : RAM.Program)
    (body : RAM.Block) : RAM.Program :=
  levelsProgram k levels (source k cut body)

variable (c : Ordinary.Rules) (r : Rates) (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Exact.Registered c d hd (h.aut (d := d)).order)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)
    {k : ℕ} (hk : 45 ≤ k)
    (L : Frame.Orbits.Levels 40 k (frameServices r h))
    {pick : TerminalSelector} (P : Partitioner k pick)
    (R : Continuation k (registered c r h ordinary correct priced pick))

theorem promotedLevelsProgram_bound :
    let K := levelsKernel r h hk L
    let B := registered c r h ordinary correct priced pick
    let I := Frame.Kernel.service (M := B.strategy) K.actual le_rfl
      (algorithm P R).expansion r.operation
    let C := combinedC (4865+coefficient (deg := 40) le_rfl) I.C I.b *
      2^(I.a*5*loglogUp 5) + 9
    let t := combinedExponent (max 8 (exponent (deg := 40) le_rfl+2)) I.b
    ∀ n d (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      GI.Answers (promotedLevelsProgram k L.code P.code R.code)
        G H input (Budget C I.a t n d) :=
  Alternative.Promoted.bound (M := (registered c r h ordinary correct priced pick).strategy)
    (levelsKernel r h hk L) (algorithm P R) r.operation

include hk L P R in
theorem main_of_models_and_promotedLevels : UniformGI :=
  Alternative.Promoted.uniform (M := (registered c r h ordinary correct priced pick).strategy)
    (levelsKernel r h hk L) (algorithm P R) r.operation

end GI
