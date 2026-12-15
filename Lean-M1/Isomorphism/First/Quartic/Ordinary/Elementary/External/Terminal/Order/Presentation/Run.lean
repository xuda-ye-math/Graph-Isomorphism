import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Presentation.Motion
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Presentation.Path

/-!
# The installed evaluation roster and ordered routes for all ambient generators
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.Presentation

open Formula Image GI.RAM.Quartic.Spectral GI.Faithful
open GI.Vector.Coordinates GI.Vector.Affine.Frame.Coordinate
open Mixed.EvaluationRAM Mixed.EvaluationRAM.Header

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {e : β → α}
    {d : α → ℕ} {z : ∀ i, Point (d i)} [∀ i, Nontrivial (z i).M.V]
    {r : ∀ i, Fin (z i).C.lineRows.length}

abbrev listedAt {d : ℕ} (z : Point d) [Nontrivial z.M.V] (r : Fin z.C.lineRows.length)
    (j : Fin (z.evalCell r).D.ambient.length) : Ambient z r :=
  (z.evalCell r).D.ambient.get j

theorem atIndex (h : Shown Γ z) (hr : Num Γ (fun i => (r i).val))
    (j : ∀ i, Fin ((z i).evalCell (r i)).D.ambient.length)
    (hj : Num Γ (fun i => (j i).val)) :
    RouteData Γ z (fun i => path (z i) (r i) (listedAt (z i) (r i) (j i))) :=
  route h hr (fun i => listedAt (z i) (r i) (j i)) ((source h hr).motion j hj)

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.Presentation

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Mixed.EvaluationRAM

variable {α : Type} {Γ : Formula.Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}
    (w : Shown Γ z) [∀ i, Nontrivial (z i).M.V] (r : ∀ i, Fin (z i).C.lineRows.length)
    (hr : Num Γ (fun i => (r i).val))
include w hr

theorem Shown.evalRoster : Roster Γ (fun i => (z i).evalCell (r i)) :=
  (Presentation.source w hr).roster

theorem Shown.ambientRoute (j : ∀ i, Fin ((z i).evalCell (r i)).D.ambient.length)
    (hj : Num Γ (fun i => (j i).val)) :
    RouteData Γ z (fun i => (z i).C.independentRoute (z i).main (r i)
      (((z i).evalCell (r i)).D.ambient.get (j i))) :=
  Presentation.atIndex w hr j hj

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
