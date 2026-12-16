import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Roster.Context

/-!
# Moving a readable list index through maps and embeddings
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.Presentation

open Formula Image GI.RAM.Quartic.Spectral GI.Faithful
open GI.Vector.Coordinates GI.Vector.Affine.Frame.Coordinate
open Mixed.EvaluationRAM Mixed.EvaluationRAM.Header

variable {α : Type} {Γ : Formula.Context α} {X Y : α → Type}
    {l : ∀ i, List (X i)} {a : ∀ i, X i} {b : ∀ i, Y i}

theorem mapped (f : ∀ i, X i → Y i) (h : At Γ l a) :
    At Γ (fun i => (l i).map (f i)) (fun i => f i (a i)) := by
  obtain ⟨j,hj,eq⟩ := h
  refine ⟨fun i => Fin.cast (List.length_map _).symm (j i),hj,fun i => ?_⟩
  dsimp only
  rw [← eq i]
  simp only [List.get_eq_getElem,List.getElem_map,Fin.val_cast]

theorem recover (f : ∀ i, X i → Y i) (g : ∀ i, Y i → X i)
    (hg : ∀ i, Function.LeftInverse (g i) (f i))
    (h : At Γ (fun i => (l i).map (f i)) b) :
    At Γ l (fun i => g i (b i)) := by
  obtain ⟨j,hj,eq⟩ := h
  refine ⟨fun i => Fin.cast (List.length_map _) (j i),hj,fun i => ?_⟩
  dsimp only
  rw [← eq i]
  simp only [List.get_eq_getElem,List.getElem_map,Fin.val_cast,hg i _]

theorem unmap (f : ∀ i, X i → Y i)
    (h : At Γ (fun i => (l i).map (f i)) b) :
    ∃ a : ∀ i, X i, At Γ l a ∧ ∀ i, f i (a i) = b i := by
  obtain ⟨j,hj,eq⟩ := h
  let k := fun i => Fin.cast (List.length_map (as := l i) (f i)) (j i)
  refine ⟨fun i => (l i).get (k i),⟨k,hj,fun _ => rfl⟩,fun i => ?_⟩
  dsimp only
  rw [← eq i]
  simp only [k,List.get_eq_getElem,List.getElem_map,Fin.val_cast]

theorem bindEq {l' : ∀ i, List (X i)} {a' : ∀ i, X i}
    (h : At Γ l a) (ls : ∀ i, l i = l' i) (v : ∀ i, a i = a' i) :
    At Γ l' a' :=
  funext ls ▸ funext v ▸ h

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.Presentation
