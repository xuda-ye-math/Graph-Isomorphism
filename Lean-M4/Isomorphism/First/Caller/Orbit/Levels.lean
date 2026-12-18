import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import Isomorphism.First.Caller.Orbit.Resolved
import Isomorphism.First.Caller.Restrict.Program

/-!
# Registered composition after the complete outer orbit sweep

The executable restriction routine computes and compresses each
orbit before the hierarchy receives it. All orbit intersections
use the verified one-block routine at the same frame width.
-/

noncomputable section

namespace GI

open GI.Faithful GI.Tables GI.Graph.FirstPlans GI.GraphCost GI.Graph.Rooted
open GI.Graph.FirstPlans.Alternative.Candidate.Source

def levelsProgram (k : ℕ) (levels large : RAM.Block) : RAM.Program :=
  restrictedProgram k (Frame.Orbits.restriction.program 104) levels large

variable (c : Ordinary.Rules) (r : Rates) (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Exact.Registered c d hd (h.aut (d := d)).order)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)
    {k : ℕ} (hk : 45 ≤ k)
    (L : Frame.Orbits.Levels 40 k (frameServices r h))
    (S : Algorithm k (registeredStrategy c r h ordinary correct priced))

def levelsKernel : Frame.Resolve.RawKernel 40 k (frameTables r h) :=
  restrictedKernel r h hk Frame.Orbits.restriction L

theorem levelsProgram_bound :
    let K := levelsKernel r h hk L
    let I := Frame.Kernel.service (M := registeredStrategy c r h ordinary correct priced)
      K.actual le_rfl S.expansion r.operation
    let C := combinedC (4865+coefficient (deg := 40) le_rfl) I.C I.b *
      2^(I.a*5*loglogUp 5) + 9
    let t := combinedExponent (max 8 (exponent (deg := 40) le_rfl+2)) I.b
    ∀ n d (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      GI.Answers (levelsProgram k L.code S.code)
        G H input (Budget C I.a t n d) :=
  restrictedProgram_bound c r h ordinary correct priced hk Frame.Orbits.restriction L S

include hk L S in
theorem main_of_models_and_levels : UniformGI :=
  main_of_models_and_restricted c r h ordinary correct priced hk Frame.Orbits.restriction L S

end GI
