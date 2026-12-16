import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Cover.Search
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Images

/-!
# The accepted orbit and the enlarged cover in row order
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open Formula Image GI.Position.Equalizer GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.Tables

open GI.Position.Batches Local
open GI.RAM.First.Affine.Chart

variable {α β : Type} {Γ : Context α} {Δ : Context β} {a : α → Task}

theorem selected_points (a : Task) (B : Finset (board a).X) (hit : a.N.search = some B) :
    a.N.selectedRows.points = (a.N.trial B).map (a.N.seedAction.act B) := by
  unfold GI.Position.Batches.Mixed.Node.selectedRows
  split
  · rename_i h
    rw [hit] at h
    contradiction
  · rename_i h
    rw [hit] at h
    cases h
    rfl

namespace Input

variable (h : Input Γ a)
include h

theorem selected : Roster Γ (board ∘ a) (fun i => (a i).N.selectedRows.points) := by
  choose B hit using h.found
  let s := fun i => (a i).N.trial (B i)
  let n := fun i => (s i).length
  have t := h.trial B hit
  apply Archive.Visible.congr (l := fun i => (s i).map ((a i).N.seedAction.act (B i)))
    _ (fun i => (selected_points _ _ (hit i)).symm)
  apply Archive.map s (fun i => (a i).N.seedAction.act (B i))
    (t.count.congr fun _ => List.length_map _)
  apply moved (Γ := Γ.bindFin n) (a := a ∘ Sigma.fst) (I := fun z => B z.1)
    ((h.located B hit).liftFin n) (fun z => (s z.1).get z.2)
  let j : ∀ z : Σ i, Fin (n i), Fin ((s z.1).map (a z.1).act).length :=
    fun z => ⟨z.2.val, by rw [List.length_map]; exact z.2.isLt⟩
  apply Word.congr ((t.liftFin n).get (h.width.liftFin n) (i := j) (Num.finIndex Γ n))
  intro z
  simp only [List.get_eq_getElem,List.getElem_map,j,s,Function.comp_apply]

theorem cover : Roster Γ (board ∘ a) (fun i => (a i).C.p.points) := by
  let s := fun i => (a i).N.selectedRows.points
  let l := fun i => (a i).N.supports
  let n := fun i => (s i).length
  let m := fun z : Σ i, Fin (n i) => (l z.1).length
  apply dedup (A := board ∘ a) (l := fun i => ((s i) ×ˢ (l i)).map (fun u => u.1 ∪ u.2))
  apply Archive.product s l (fun _ u => u.1 ∪ u.2)
    (Archive.Visible.count h.selected) (Archive.Visible.count h.supports)
  exact Shown.union (Γ := (Γ.bindFin n).bindFin m)
    (A := fun z => board (a z.1.1)) (I := fun z => (s z.1.1).get z.1.2)
    (J := fun z => (l z.1.1).get z.2)
    ((Archive.Visible.entries h.selected).liftFin m)
    (Archive.Visible.entries (Archive.Visible.liftFin h.supports n))

theorem atRow (j : ∀ i, Fin (a i).C.p.points.length) (hj : Num Γ (fun i => (j i).val)) :
    Shown Γ (board ∘ a) (fun i => (a i).C.p.atRow (j i)) :=
  Archive.Visible.get h.cover j hj

end Input

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

