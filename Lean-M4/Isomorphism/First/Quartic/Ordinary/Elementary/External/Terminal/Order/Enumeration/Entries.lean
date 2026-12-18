import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Tokens
import Isomorphism.First.Enumeration.Mixed.Roster.Values

/-!
# Listing the distinct values at one moving slot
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

variable (h : Parsed Γ z r) (a : ∀ i, ((z i).atom (r i)).Small)
    (ha : Active Γ z (fun i => (a i).val))
include h ha

theorem readable :
    FirstToken.Visible Γ (fun i => ((z i).atom (r i)).catalog (a i))
      (fun i g => (z i).u g.val) where
  degree := h.shown.data.degree
  list := h.shown.layers.activeRepresentatives _ ha (fun i => (z i).hd)
    h.shown.degree h.shown.scale (fun i => (z i).main)
  valid {_} {_} {e} inc := (h.weaken inc).reads (fun i => a (e i)) (ha.weaken inc)
  same {_} {_} {e} inc := (h.weaken inc).readsSame (fun i => a (e i)) (ha.weaken inc)

theorem items :
    Coded Γ (fun i => ((z i).atom (r i)).keyOf (a i))
      (fun i => ((z i).atom (r i)).items (a i)) :=
  (h.readable a ha).items (fun i => (((z i).atom (r i)).smallGroup (a i)).dec)
    (fun i => (((z i).atom (r i)).smallGroup (a i)).roster)
    (fun i => ((z i).atom (r i)).smallToken_roster (a i))

theorem readSlot (x : ∀ i, ((z i).atom (r i)).SlotValue (a i))
    (g : ∀ i, (z i).C.slotFix (a i).val)
    (hg : Scan.Table Γ (fun i => (z i).u (g i).val))
    (ok : ∀ i, ((z i).atom (r i)).smallToken (a i) (g i) = some (x i)) :
    Spectral.At Γ (fun i => ((z i).atom (r i)).items (a i)) x :=
  (h.readable a ha).read _ (h.items a ha)
    (fun i => ((z i).atom (r i)).items_distinct (a i))
    (fun i => ((z i).atom (r i)).items_full (a i)) x g hg ok

theorem preimage (x : ∀ i, ((z i).atom (r i)).SlotValue (a i))
    (hx : Spectral.At Γ (fun i => ((z i).atom (r i)).items (a i)) x) :
    Scan.Table Γ (fun i => (z i).u (((z i).atom (r i)).preimage (a i) (x i)).val) :=
  (h.readable a ha).recover _ (h.items a ha) x hx

end Parsed
end GI.RAM.First.Quartic.Inflation.Affine.Terminal
