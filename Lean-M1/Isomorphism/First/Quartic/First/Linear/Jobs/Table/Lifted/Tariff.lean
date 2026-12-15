import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Chain

/-!
# Pricing the marked quotient at the true degree

The polynomial padding changes the list of generators, but its
bound has parameter exponent zero. We may therefore use the size
estimate with the original image parameter in the tariff.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous.Terminal

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Tables.Fixed
open Primitive.Labelled.Subsets (Place Permit RunsAt)


namespace PrimitiveCase

variable (c : PrimitiveCase)

abbrev cap := Row.Tariff.budget (Row.seed 0) c.x.d (c.x.t.measure c.x.R)

theorem area : Label.allowance (Fixed.Quartic.Labels.marks c.x.hd c.radical).m
    (Fixed.Quartic.width c.x.d) ≤ c.cap := by
  let R := c.x.R
  let t := c.x.t
  let P := Power.presentation R t 13
  have hN : t.measure R ≤ t.measure P := Power.original R t 13
  have hpoly : t.measure P ≤ (Power.polynomial 13).eval (Scales.mk c.x.d).P (t.measure R) := by
    simpa only [Power.polynomial,GI.Bound.Monomial.eval,Nat.pow_zero,Nat.one_mul]
      using Power.size R t 13
  have hw := Row.Tariff.covers (Row.seed 0) c.x.hd (t.min_measure R) (t.min_measure P) hpoly
  exact Row.Upper.area (R := P) (t := t) (x := c.image) c.x.hd c.radical hN hw.1

def source : Cover.Source where
  d := c.x.d
  hd := c.x.hd
  x := c.image
  z := (Fixed.Quartic.prepare (Row.seed 0) c.image).z
  canonical := Fixed.Quartic.Canonical.prepared (Row.seed 0) c.image
  cap := c.cap
  area := c.area

end PrimitiveCase

theorem Known.cap {α : Type} {Γ : Context α} {c : α → PrimitiveCase} (k : Known Γ c) :
    Num Γ (fun i => (c i).cap) :=
  Cap.fixed_power (k.request.mul k.measure) (Row.Tariff.weight (Row.seed 0))


end GI.Quartic.TableRAM.Lifted
