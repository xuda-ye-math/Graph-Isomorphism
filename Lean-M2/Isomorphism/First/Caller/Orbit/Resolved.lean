import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import Isomorphism.First.Caller.Orbit.Registered
import Isomorphism.First.Caller.Meet.Realization
import Isomorphism.First.Alternative.Candidate.Source.Registered

/-!
# Registered composition with the verified orbit intersections

Each row contributes one genuine orbit visit. The ordinary meet is
compiled to its complete one-block dialogue, including the empty
branches. The remaining hierarchy and large candidate routines are
both synchronous blocks.
-/

noncomputable section

namespace GI

open GI.Faithful GI.Tables GI.Graph.FirstPlans GI.GraphCost GI.Graph.Rooted
open GI.Graph.FirstPlans.Alternative.Candidate.Source

def restrictedProgram (k : ℕ) (restrict : RAM.Program) (levels large : RAM.Block) :
    RAM.Program :=
  orbitProgram k restrict levels (RAM.First.Meet.engine 40).code (lower k large)

variable (c : Ordinary.Rules) (r : Rates) (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Exact.Registered c d hd (h.aut (d := d)).order)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)
    {k : ℕ} (hk : 45 ≤ k) (R : Frame.Orbits.Restriction)
    (L : Frame.Orbits.Levels 40 k (frameServices r h))
    (S : Algorithm k (registeredStrategy c r h ordinary correct priced))

def restrictedKernel : Frame.Resolve.RawKernel 40 k (frameTables r h) :=
  Frame.Orbits.assemble R L
    (Frame.Orbits.Meet.build 40 k (Fixed.Prefix.finalRates r modelExponent) hk)

theorem restrictedProgram_bound :
    let K := restrictedKernel r h hk R L
    let I := Frame.Kernel.service (M := registeredStrategy c r h ordinary correct priced)
      K.actual le_rfl S.expansion r.operation
    let C := combinedC (4865+coefficient (deg := 40) le_rfl) I.C I.b *
      2^(I.a*5*loglogUp 5) + 9
    let t := combinedExponent (max 8 (exponent (deg := 40) le_rfl+2)) I.b
    ∀ n d (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      GI.Answers (restrictedProgram k (R.program 104) L.code S.code)
        G H input (Budget C I.a t n d) :=
  blocksProgram_bound c r h ordinary correct priced (restrictedKernel r h hk R L) S

include hk R L S in
theorem main_of_models_and_restricted : UniformGI :=
  main_of_models_and_blocks c r h ordinary correct priced (restrictedKernel r h hk R L) S

end GI
