import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Installed
import GIMachine.First.Direct.Extension.Stabilizer
import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Columns.Generators

/-!
# Reading the uncompressed generator list at one label
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.Tables

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}

private theorem values {G : Type} [Group G] {k m n : ℕ} (D : Numbered k n G)
    (ρ : RightAction G (Fin m)) (i : Fin m) :
    (Fixed.Scope.stabilizer D ρ i).gens.map (fun g => g.val) =
      Sift.stabilizerList ρ i D.gens :=
  inside_map _ _ (by rw [Sift.stabilizerList_correct, D.generated, top_inf_eq])

theorem Shown.rawGens (w : Shown Γ z) [∀ i, Nontrivial (z i).M.V]
    (r : ∀ i, Fin (z i).C.lineRows.length) (hr : Num Γ (fun i => (r i).val)) :
    PermList Γ (fun i => ((z i).C.rawGens (r i)).map (fun g => (z i).u g.val)) := by
  let R := fun i => GI.Vector.Homogeneous.Relative.presentation (z i).M
  let a := fun i => (z i).C.columnChart.labels
  have ha : PermList Γ (fun i => (z i).M.gens.map (a i).toPerm) :=
    Word.congr w.labels.gens fun i =>
      congrArg (Codec.permutation (z i).C.lineRows.length).list.put (z i).actualOrder
  have pairs := Direct.Extension.paired (fun i => (z i).M.gens)
    (fun i => (z i).u) (fun i => (a i).toPerm)
    w.data.degree w.layers.count w.data.perms ha
  have h := Direct.Extension.ordered R a r (fun i => (z i).u) w.data.degree
    w.layers.count hr pairs
  apply Word.congr h
  intro i
  apply congrArg (Codec.permutation (z i).m).list.put
  have e : ((Fixed.Scope.stabilizer (R i) (a i) (r i)).gens.map (fun g => g.val)) =
      ((z i).C.rawGens (r i)).map (fun g => g.val) := by
    rw [(z i).C.rawGens_values]
    exact values (R i) (a i) (r i)
  simpa only [List.map_map,Function.comp_def] using congrArg (List.map (z i).u) e

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
