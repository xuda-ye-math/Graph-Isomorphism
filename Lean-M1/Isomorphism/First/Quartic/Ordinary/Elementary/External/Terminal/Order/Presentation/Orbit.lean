import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Presentation.Local
import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Independent.Ambient

/-!
# Recovering the source slot and the component of an ambient letter

The outer permutation sends the output slot to its input. The
local multiplier is read there, in the same numbered local group
as the output, and its coordinate at the representative of the
output orbit is extracted.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.Presentation

open Formula Image GI.RAM.Quartic.Spectral GI.Faithful
open GI.Vector.Coordinates GI.Vector.Affine.Frame.Coordinate
open Mixed.EvaluationRAM Mixed.EvaluationRAM.Header

section
variable {d : ℕ} (z : Point d) [Nontrivial z.M.V] (r : Fin z.C.lineRows.length)

abbrev Ambient := z.C.independentAmbient z.main r

def formal (w : Ambient z r) : (z.evalCell r).Y.ambient := w

def component (j : (z.C.rawOrbit r).Rep) (v : (z.evalCell r).G) : types z r j :=
  (show ∀ k, types z r k from v) j

theorem component_insert (j : (z.C.rawOrbit r).Rep) (u : types z r j) :
    component z r j (insert z r j u) = u := LocalProduct.extract (types z r) j u

abbrev path (w : Ambient z r) := z.C.independentRoute z.main r w

variable (w : Ambient z r) (a : z.C.activeSlots)

abbrev sourceRow := (path z r w).source a
abbrev multiplier := (formal z r w).val.base (rows z r (sourceRow z r w a))
abbrev value := component z r (kind z r a) (multiplier z r w a)

theorem row_eq :
    (formal z r w).val.outer (rows z r a) = rows z r (sourceRow z r w a) :=
  z.C.independent_source z.main r w a

theorem row_color :
    (z.evalCell r).Y.color (rows z r (sourceRow z r w a)) =
      (z.evalCell r).Y.color (rows z r a) :=
  (congrArg (z.evalCell r).Y.color (row_eq z r w a)).symm.trans
    ((z.evalCell r).Y.color_eq (formal z r w) _)

theorem letter_eq :
    (path z r w).letter a =
      ((z.C.rawOrbit r).transport (sourceRow z r w a)).val⁻¹ *
        (z.C.activeRepresentative z.main (anchor z r a) (value z r w a)).val *
          ((z.C.rawOrbit r).transport a).val :=
  z.C.independent_letter z.main r w a

end

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.Presentation
