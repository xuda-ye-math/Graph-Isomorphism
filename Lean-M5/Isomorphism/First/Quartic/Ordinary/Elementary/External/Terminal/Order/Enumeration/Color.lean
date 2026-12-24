import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.ColorSites
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Moved

/-!
# Color equality and position images for a mixed row
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Source.Atoms
open Mixed.EvaluationRAM.Header Mixed

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
attribute [local irreducible] Frame.Chief.letterCount

variable {α : Type} {Γ : Context α}
    {d : α → ℕ} {z : ∀ i, Point (d i)} [∀ i, Nontrivial (z i).M.V]
    {r : ∀ i, (z i).Row}

private theorem casesImage {X : α → Type} {P : α → Prop}
    {l : ∀ i, List (X i)} {a : ∀ i, X i}
    (v : ∀ i, X i → X i) (hp : Num Γ (fun i => bit (P i)))
    {b : ∀ i : Subtype P, X i.val} {c : ∀ i : {i // ¬ P i}, X i.val}
    (eb : (fun i : Subtype P => a i.val) = b)
    (ec : (fun i : {i // ¬ P i} => a i.val) = c)
    (yes : Spectral.At (Γ.reindex (@Subtype.val α P)) (fun i => l i.val)
      (fun i => v i.val (b i)))
    (no : Spectral.At (Γ.reindex (@Subtype.val α (fun i => ¬ P i))) (fun i => l i.val)
      (fun i => v i.val (c i))) :
    Spectral.At Γ l (fun i => v i (a i)) := by
  subst b c
  exact casesAt hp yes no

namespace Parsed

variable (h : Parsed Γ z r)
include h

theorem sameColor
    (s : PermList Γ (fun i => ((z i).atom (r i)).gens.map ((z i).rowAct (r i))))
    (a b : ∀ i, ((z i).atom (r i)).Address)
    (ha : Sites Γ z r a) (hb : Sites Γ z r b) :
    Num Γ (fun i => bit (((z i).atom (r i)).table.color (a i) =
      ((z i).atom (r i)).table.color (b i))) := by
  have first := Active.equal (h.anchorColor a ha s) (h.anchorColor b hb s)
  have rest := Atoms.allConstants (Γ := Γ) (X := Fin 4) (p := fun i k =>
    ((z i).atom (r i)).colorBit (a i) k = true ↔ ((z i).atom (r i)).colorBit (b i) k = true)
    (fun k => Atoms.iffBit (h.colorBit a ha k) (h.colorBit b hb k))
  exact (bit_and first rest).congr fun i =>
    congrArg bit (propext (((z i).atom (r i)).color_iff (a i) (b i)).symm)

attribute [local irreducible] Frame.Chief.AtomRow.outer

private theorem moveLeft (u : ∀ i, ((z i).atom (r i)).subgroup)
    (hu : Scan.Table Γ (fun i => (z i).rowAct (r i) (u i).val))
    {P : α → Prop} (b : ∀ i : Subtype P, ((z i.val).atom (r i.val)).Small)
    (hb : Active (Γ.reindex (@Subtype.val α P)) (fun i => z i.val) (fun i => (b i).val)) :
    Sites (Γ.reindex (@Subtype.val α P)) (fun i => z i.val) (fun i => r i.val)
      (fun i => ((z i.val).atom (r i.val)).outer (u i.val) (Sum.inl (b i))) :=
  (h.reindex (@Subtype.val α P)).moveSmall (fun i => u i.val)
    (hu.reindex (@Subtype.val α P)) b hb

private theorem moveRight (u : ∀ i, ((z i).atom (r i)).subgroup)
    (hu : Scan.Table Γ (fun i => (z i).rowAct (r i) (u i).val))
    {P : α → Prop} (j : ∀ i : Subtype P, ((z i.val).atom (r i.val)).Big)
    (t : ∀ i : Subtype P, RetainedLetters (((z i.val).atom (r i.val)).labels (j i)))
    (hj : Active (Γ.reindex (@Subtype.val α P)) (fun i => z i.val) (fun i => (j i).val))
    (ht : Num (Γ.reindex (@Subtype.val α P)) (fun i => (t i).2.val.val)) :
    Sites (Γ.reindex (@Subtype.val α P)) (fun i => z i.val) (fun i => r i.val)
      (fun i => ((z i.val).atom (r i.val)).outer (u i.val)
        (((z i.val).atom (r i.val)).letter (j i) (t i))) :=
  (h.reindex (@Subtype.val α P)).moveLetter (fun i => u i.val)
    (hu.reindex (@Subtype.val α P)) j t hj ht

theorem moved (u : ∀ i, ((z i).atom (r i)).subgroup)
    (hu : Scan.Table Γ (fun i => (z i).rowAct (r i) (u i).val))
    (a : ∀ i, ((z i).atom (r i)).Address) (ha : Sites Γ z r a) :
    Sites Γ z r (fun i => ((z i).atom (r i)).outer (u i) (a i)) := by
  obtain ⟨P,hp,⟨b,hb,eb⟩,⟨j,t,hj,ht,et⟩⟩ := h.splitSites a ha
  exact casesImage (a := a) (l := fun i => ((z i).atom (r i)).positions)
    (fun i => ((z i).atom (r i)).outer (u i)) hp eb et
    (h.moveLeft u hu b hb) (h.moveRight u hu j t hj ht)

end Parsed
end GI.RAM.First.Quartic.Inflation.Affine.Terminal
