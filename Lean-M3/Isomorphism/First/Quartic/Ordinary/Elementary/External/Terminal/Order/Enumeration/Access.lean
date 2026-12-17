import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Tables
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Color

/-!
# Access to a mixed row through its visible positions and local lists
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra GI.Primitive
open GI.Faithful.Ordinary.Elementary.Completion.Ticket
open Mixed.EvaluationRAM GI.RAM.ShortRead

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

attribute [local irreducible] Frame.Chief.letterCount

open Mixed.EvaluationRAM.Header Mixed LabelScheme

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {d : α → ℕ} {z : ∀ i, Point (d i)} [∀ i, Nontrivial (z i).M.V]
    {r : ∀ i, (z i).Row}

namespace Parsed

variable (h : Parsed Γ z r)
    (s : PermList Γ (fun i => ((z i).atom (r i)).gens.map ((z i).rowAct (r i))))
    (g : ∀ i, ((z i).atom (r i)).group)
include h s

theorem evalTable (a : ∀ i, ((z i).atom (r i)).Address) (ha : Sites Γ z r a) :
    LocalTable Γ (fun i => Header.values ((z i).evalCell (r i) (g i)) (a i)) :=
  h.entryTable s a ha

theorem access : Access Γ (fun i => (z i).evalCell (r i) (g i)) where
  count := h.addresses.count
  copies i := ((z i).atom (r i)).entries_copies
  same {_} {_} {e} inc :=
    (h.weaken inc).sameColor (Word.pull s e inc.port inc.value)
  length {_} {_} {e} inc a ha :=
    ((h.weaken inc).evalTable (Word.pull s e inc.port inc.value)
      (fun i => g (e i)) a ha).length.congr fun _ => List.length_map _
  unit {_} {_} {e} inc a ha :=
    ((h.weaken inc).evalTable (Word.pull s e inc.port inc.value)
      (fun i => g (e i)) a ha).unit
  multiply {_} {_} {e} inc a ha :=
    ((h.weaken inc).evalTable (Word.pull s e inc.port inc.value)
      (fun i => g (e i)) a ha).multiply

end Parsed
end GI.RAM.First.Quartic.Inflation.Affine.Terminal
