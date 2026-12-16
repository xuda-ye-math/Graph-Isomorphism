import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Cell
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Columns.Read

/-!
# Projecting the input pair for the prime-field line test

The number of coefficients, their ordering and their prime-field
encoding are all taken from the same displayed quotient basis.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open Mixed.EvaluationRAM ChiefScan.Layers

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}
    [∀ i, Nontrivial (z i).M.V] (w : Shown Γ z)
    (r : ∀ i, Fin (z i).C.lineRows.length) (hr : Num Γ (fun i => (r i).val))

include w hr

theorem Shown.dimension :
    Num Γ (fun i => ((z i).evalCell (r i)).n) :=
  w.layers.labelDimension (r := r) hr

set_option maxHeartbeats 800000 in
theorem Shown.projected (v : ∀ i, (z i).M.V)
    (hv : Word Γ (fun i => Elimination.row (z i).M.coords.tests (v i))) :
    CoordinatesAt Γ (fun i => (z i).evalCell (r i))
      (fun i => ((z i).C.rawAction (r i)).π (v i)) := by
  let n := fun i => (labelSplit (fun i => (z i).C) r i).size
  exact (w.layers.liftFin n).powerCoordinate (r := fun a => r a.1) (hr.liftFin n)
    (v := fun a => v a.1) (hv.liftFin n) (j := Sigma.snd) (Num.finIndex Γ n)

theorem Shown.feed (lifts : Lifts Γ (fun i => (z i).evalCell (r i))) :
    Feed Γ (fun i => (z i).evalCell (r i)) :=
  ⟨w.data.scalarBasis (fun i => (z i).C),w.dimension r hr,
    w.projected r hr (fun i => (z i).y.source) w.left,
    w.projected r hr (fun i => (z i).y.target) w.right,lifts⟩

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
