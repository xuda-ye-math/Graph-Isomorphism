import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Task
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Columns.Observe
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Restore.Direct

/-!
# Genuine observations for the installed scalar test

The quotient is observed in the expanded coordinates of the projected
columns. Both the field basis and the genuine action agree with those
used by the installed recovery task.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open ChiefScan.Layers
open scoped Classical

attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule

namespace Point

variable {d : ℕ} (z : Point d) [Nontrivial z.M.V] (r : Fin z.C.lineRows.length)

abbrev measurements := Columns.restrict z.C.scalarBasis (z.C.columns (z.C.solverLabel r)).coords

abbrev observePrime : Module (ZMod (z.restoreTask r).p) (z.restoreTask r).V :=
  inferInstanceAs (Module (ZMod z.p) (z.C.indexedFamily.W (z.C.solverLabel r)))

attribute [local instance] observePrime

theorem observeTower : IsScalarTower (ZMod (z.restoreTask r).p)
    (z.restoreTask r).F (z.restoreTask r).V :=
  inferInstanceAs (IsScalarTower (ZMod z.p) z.M.powerBase.K
    (z.C.indexedFamily.W (z.C.solverLabel r)))

attribute [local instance] observeTower

def reading : (z.restoreTask r).Reading :=
  (z.restoreTask r).direct (z.measurements r)

end Point

attribute [local instance] Point.observePrime Point.observeTower

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}
    [∀ i, Nontrivial (z i).M.V] (w : Shown Γ z)
    (r : ∀ i, Fin (z i).C.lineRows.length) (hr : Num Γ (fun i => (r i).val))

include w hr

theorem Shown.restoreVisible :
    Restore.Visible Γ (fun i => (z i).restoreTask (r i)) (fun i => (z i).reading (r i)) := by
  refine Restore.directVisible (fun i => (z i).restoreTask (r i))
    (fun i => (z i).measurements (r i)) w.data.degree
    (w.layers.columnChart (r := r) hr).space
    (w.layers.powerRow (r := r) hr (v := fun i => (z i).y.source) w.left) ?_
  intro β Δ e a he g hg
  have w' := w.pull e a he
  have hr' := hr.pull e a he
  exact ⟨w'.layers.genuineRow (r := fun i => r (e i)) hr'
    (v := fun i => (z (e i)).y.source) w'.left g hg,
    w'.layers.genuineRow (r := fun i => r (e i)) hr'
      (v := fun i => (z (e i)).y.target) w'.right g hg⟩

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
