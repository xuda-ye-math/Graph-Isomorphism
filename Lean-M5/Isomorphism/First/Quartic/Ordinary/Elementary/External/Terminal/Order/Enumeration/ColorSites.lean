import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Cases
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.ColorCode
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Orbit

/-!
# Testing whether two numbered positions have the same color

Orbit transport determines the representative of an ordinary slot.
On a retained atom the four membership tests recover the remaining
part of the color key.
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

variable (h : Parsed Γ z r) (a : ∀ i, ((z i).atom (r i)).Address)
    (ha : Sites Γ z r a)
include h ha

theorem isLetter : Num Γ (fun i => bit (((z i).atom (r i)).letterColor
    (((z i).atom (r i)).table.color (a i)))) :=
  (bit_not (bit_isZero (h.offsetOf ha))).congr fun i =>
    congrArg bit (propext (((z i).atom (r i)).letter_iff (a i)).symm)

theorem colorBit (k : Fin 4) :
    Num Γ (fun i => bit (((z i).atom (r i)).colorBit (a i) k = true)) := by
  obtain ⟨P,hp,⟨u,_,eu⟩,⟨j,t,hj,ht,et⟩⟩ := h.splitSites a ha
  apply cases_word hp
  · apply (Num.const _ 0).ones.congr
    intro i
    dsimp only
    rw [show a i.val = _ from congrFun eu i]
    exact congrArg ones (bit_false Bool.false_ne_true).symm
  let e := @Subtype.val α (fun i => ¬ P i)
  have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
  have sets := h.table inc (fun i => (j i).val) hj
    (fun i => ((z (e i)).atom (r (e i))).compressed (j i))
  apply ((sets.sets k).mem (fun i => (t i).2.val) ht).ones.congr
  intro i
  dsimp only
  rw [show a i.val = _ from congrFun et i]
  exact congrArg ones (congrArg bit (propext
    (((z i.val).atom (r i.val)).pattern_eq (j i) (t i) k)))

variable (s : PermList Γ (fun i => ((z i).atom (r i)).gens.map ((z i).rowAct (r i))))
include s

theorem anchorColor :
    Active Γ z (fun i => ((z i).atom (r i)).colorSlot (a i)) := by
  obtain ⟨P,hp,⟨u,hu,eu⟩,⟨j,_,hj,_,et⟩⟩ := h.splitSites a ha
  apply casesAt hp
  · let e := @Subtype.val α P
    have hs := ((h.reindex e).transports (s.reindex e) u hu).1
    apply Spectral.At.congr hs
    intro i
    rw [show a i.val = _ from congrFun eu i]
    rfl
  apply Spectral.At.congr hj
  intro i
  rw [show a i.val = _ from congrFun et i]
  rfl

end Parsed
end GI.RAM.First.Quartic.Inflation.Affine.Terminal
