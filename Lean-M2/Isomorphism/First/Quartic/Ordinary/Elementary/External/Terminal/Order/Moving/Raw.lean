import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Moving.Scan
import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Moving.Raw
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Generators

/-!
# Orbit anchors and transports for a raw label
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.Vector.Coordinates

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}
    (w : Shown Γ z) [∀ i, Nontrivial (z i).M.V]

include w

theorem Shown.activeScan (r : ∀ i, Fin (z i).C.lineRows.length)
    (hr : Num Γ (fun i => (r i).val))
    (a : ∀ i, (z i).C.activeSlots)
    (ha : Spectral.At Γ (fun i => (z i).C.activeRows) a) :
    Spectral.At Γ (fun i => (z i).C.activeRows)
      (fun i => ((z i).C.rawOrbit (r i)).anchor (a i)) ∧
    Scan.Table Γ (fun i => (z i).u (((z i).C.rawOrbit (r i)).transport (a i)).val) :=
  w.layers.activeScan a ha (fun i => (z i).C.rawStabilizer (r i))
    (fun i => (z i).C.rawGens (r i)) (fun i => (z i).C.rawGens_top (r i)) (w.rawGens r hr)

end GI.RAM.First.Quartic.Inflation.Affine.Terminal

