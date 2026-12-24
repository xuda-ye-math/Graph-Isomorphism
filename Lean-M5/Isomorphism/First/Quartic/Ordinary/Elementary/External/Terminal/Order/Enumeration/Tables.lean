import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Small
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Algebra

/-!
# Local multiplication tables at arbitrary mixed positions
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
include h s

theorem smallTable (a : ∀ i, ((z i).atom (r i)).Small)
    (ha : Active Γ z (fun i => (a i).val)) :
    LocalTable Γ (fun i => ((z i).atom (r i)).localEntries (.inl (a i))) :=
  ⟨h.sizeSmall a ha s,h.oneSmall a ha s,h.mulSmall a ha s⟩

theorem entryTable (a : ∀ i, ((z i).atom (r i)).Address) (ha : Sites Γ z r a) :
    LocalTable Γ (fun i => ((z i).atom (r i)).localEntries (a i)) := by
  obtain ⟨P,hp,⟨b,hb,eb⟩,⟨j,t,_,_,et⟩⟩ := h.splitSites a ha
  apply LocalTable.split hp
  · let e := @Subtype.val α P
    exact ((h.reindex e).smallTable (s.reindex e) b hb).congr fun i =>
      congrArg ((z i.val).atom (r i.val)).localEntries (congrFun eb i).symm
  apply LocalTable.identity
  intro i
  exact (congrArg ((z i.val).atom (r i.val)).localEntries (congrFun et i)).trans
    (((z i.val).atom (r i.val)).entries_large ⟨⟨j i,(t i).1⟩,(t i).2⟩)

end Parsed
end GI.RAM.First.Quartic.Inflation.Affine.Terminal
