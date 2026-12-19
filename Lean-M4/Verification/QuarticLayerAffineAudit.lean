import GITheory.FPT.Classification
import Isomorphism.First.Quartic.Ordinary.Residual.LayerProgram

/-!
# The installed ordinary affine dialogue

No descent routine, transcript oracle or orbit bound is supplied to the
replay theorem. The traversal still needs the frame invariant on the
tickets it reaches. The second check keeps that distinction explicit.
-/

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

namespace GI.Verification.QuarticLayerAffineAudit

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Components
open GI.Quartic.OrdinaryRAM.Regular

theorem positive_index {d k : ℕ} (A : Inflated.AffineSolver d (k + 1)) :
    Inflated.Two.select A = A := rfl

variable (base : Raised.Plan) (main : GI.CFSG.Factors)

theorem replay : Layers.Affine.Replay (affine base 0 main) (priced base 0 main) :=
  affine_replay base main

theorem traversal (find w : Monomial) (r : Tables.Rates) (c : ℕ → Monomial)
    (get : Sources (tariff base 0 find w r c) 0)
    (clip : clipped base 0 main find w r c get) :
    Layers.Source.NextWide (onPath base 0 find w r c main get) :=
  step base 0 main find w r c get (replay base main) clip

#print axioms positive_index
#print axioms Inflated.Two.completed
#print axioms Inflated.Two.priced
#print axioms Layers.Affine.Build.two
#print axioms Layers.Affine.Build.program
#print axioms Layers.Affine.replay
#print axioms replay
#print axioms traversal
#print axioms layerProgram

end GI.Verification.QuarticLayerAffineAudit
