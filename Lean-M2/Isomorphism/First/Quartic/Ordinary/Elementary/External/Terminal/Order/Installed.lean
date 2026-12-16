import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Images
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Separation

/-!
# Computing the labels of the installed grid

The spectral tests number the rows before any choice of coordinates
for the quotient spaces. Both the direct and the relative caller use
this same list, in the order read by the orbit algorithm.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}

def Shown.layers (w : Shown Γ z) :
    ChiefScan.Layers Γ (M := fun i => (z i).M)
      (fun i => (z i).u) (fun i => (z i).job) (fun i => (z i).C) :=
  ⟨w.data,fun i => (z i).view,w.survey⟩

namespace Point

variable {t : ℕ} (x : Point t)

theorem spectralOrder [Nontrivial x.M.V] :
    x.M.gens.map
      (x.C.spectralTable x.C.activeRows x.C.activeRows_spec x.hd x.main).val.plan.chart.labels.toPerm =
      x.M.gens.map x.C.columnChart.labels.toPerm :=
  congrArg (fun p : x.M.G →* Perm x.C.lineRows.length => x.M.gens.map p)
    (x.C.spectral_perm x.C.activeRows x.C.activeRows_spec x.hd x.main)

theorem actualOrder [Nontrivial x.M.V] :
    x.gens = x.M.gens.map x.C.columnChart.labels.toPerm :=
  congrArg (fun p : x.M.G →* Perm x.C.lineRows.length => x.M.gens.map p)
    (x.C.actual_perm x.hd x.main)

end Point

theorem Shown.labels (w : Shown Γ z) : Labels Γ z := by
  let : ∀ i, Nontrivial (z i).M.V := fun i => (z i).C.nontrivial
  refine ⟨w.layers.count,?_⟩
  have h := w.layers.generators (fun i => (z i).C.activeRows) (fun i => (z i).C.activeRows_spec)
    (fun i => (z i).hd) (fun i => (z i).main)
  have hc : PermList Γ (n := fun i => (z i).C.lineRows.length)
      (fun i => (z i).M.gens.map (z i).C.columnChart.labels.toPerm) :=
    Word.congr h fun i => congrArg (Codec.permutation (z i).C.lineRows.length).list.put
      (z i).spectralOrder
  exact Word.congr hc fun i => congrArg (Codec.permutation (z i).C.lineRows.length).list.put
    (z i).actualOrder.symm

theorem labels_visible : LabelsVisible := fun _ w => w.labels

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
