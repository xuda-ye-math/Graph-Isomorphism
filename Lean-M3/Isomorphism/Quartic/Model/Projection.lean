import GITheory.FPT.Classification
import GIReduce.Bound.Quartic.Exact.Core
import Isomorphism.First.Quartic.Projection.Plain
import Isomorphism.First.Quartic.Projection.Wide.Realize
import Isomorphism.First.Quartic.Projection.Listed.Program
import Isomorphism.First.Quartic.Projection.Cyclic.Program

/-!
# Compiling the projection down to the ordinary residual procedure

The outer layer search and the one inside the plain comparison share
one listing formula. The cyclic and wide comparisons are compiled.
The plain program runs with one extra register
reserved for the suspended wide question.
-/

noncomputable section

namespace GI.Quartic.Model

open GI.Faithful.Ordinary
open GI.RAM.QuarticProjection

variable (main : GI.CFSG.Factors) (c : Rules) (e : ℕ) {m : ℕ}

def ordinaries : ∀ d, 5 ≤ d → Faithful.OrdinaryProjection d c.index :=
  fun d _ => Inflation.classified main d c.index e

theorem ordinary_correct (d : ℕ) (hd : 5 ≤ d) : (ordinaries main c e d hd).Correct :=
  Inflation.classified_correct main d c.index e

variable (O : OrdinaryResidual (m+1) (ordinaries main c e))

def wide : WideProgram m (fun d hd =>
    (ordinaries main c e d hd).extend (ordinary_correct main c e d hd) e) :=
  Wide.program (ordinary_correct main c e) (ordinary Listed.listing e O)

def projected : Layers m (c := c) (fun d _ => Exact.projection main d c.index e) :=
  RAM.QuarticProjection.layers (c := c) Listed.listing e
    (Wide.unlisted (Cyclic.program m e) (wide main c e O))

theorem projected_code : (projected main c e O).code =
    layerCode m Listed.listing (Wide.unlisted (Cyclic.program m e) (wide main c e O)).code := rfl

end GI.Quartic.Model
