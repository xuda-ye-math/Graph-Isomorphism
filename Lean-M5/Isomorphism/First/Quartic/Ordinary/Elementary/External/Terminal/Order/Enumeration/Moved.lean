import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Sites

/-!
# Images of mixed positions under subgroup elements

A small position moves as an active slot. A retained position stays
at its slot, with its letter moved by the natural action at that slot.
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

namespace Parsed

variable (h : Parsed Γ z r) (u : ∀ i, ((z i).atom (r i)).subgroup)
    (hu : Scan.Table Γ (fun i => (z i).rowAct (r i) (u i).val))
include h hu

theorem moveSmall (b : ∀ i, ((z i).atom (r i)).Small)
    (hb : Active Γ z (fun i => (b i).val)) :
    Sites Γ z r (fun i => ((z i).atom (r i)).outer (u i) (.inl (b i))) := by
  have v := h.shown.layers.activePerm _ hb (fun i => (u i).val.val) hu
  exact h.siteSmall (fun i => ((z i).atom (r i)).split.moving (u i).val (b i)) v

theorem moveLetter (j : ∀ i, ((z i).atom (r i)).Big)
    (t : ∀ i, RetainedLetters (((z i).atom (r i)).labels (j i)))
    (hj : Active Γ z (fun i => (j i).val)) (ht : Num Γ (fun i => (t i).2.val.val)) :
    Sites Γ z r (fun i => ((z i).atom (r i)).outer (u i)
      (((z i).atom (r i)).letter (j i) (t i))) := by
  let v := fun i => (z i).atom (r i)
  let y := fun i => (⟨(t i).1,((v i).factors (u i) (j i) (t i).1).val (t i).2⟩ :
    RetainedLetters ((v i).labels (j i)))
  have p := h.natural (fun i => (j i).val) hj (fun i => (v i).compressed (j i))
    (fun i => (v i).bigFix (u i) (j i)) hu
  have hy : Num Γ (fun i => (y i).2.val.val) :=
    (p.apply (j := fun i => (t i).2.val) ht).congr fun i =>
      congrArg Fin.val ((v i).letter_value (u i) (j i) (t i).1 (t i).2).symm
  exact h.site (fun i => (v i).letter (j i) (y i)) hj (hy.add (Num.const _ 1))

end Parsed
end GI.RAM.First.Quartic.Inflation.Affine.Terminal
