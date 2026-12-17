import Isomorphism.First.Enumeration.Mixed.Atoms.Components
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Cases
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Orbit

/-!
# Reading a group entry in a single orbit coordinate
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

abbrev LocalAt (Γ : Context α) {d : α → ℕ} (z : ∀ i, Point (d i))
    [∀ i, Nontrivial (z i).M.V] (r : ∀ i, (z i).Row)
    (a : ∀ i, ((z i).atom (r i)).Address) :=
  Spectral.At Γ (fun i => ((z i).atom (r i)).localEntries (a i))

namespace LocalAt

variable (a : ∀ i, ((z i).atom (r i)).Small)

theorem toEntry
    (x : ∀ i, ((z i).atom (r i)).SlotValue (((z i).atom (r i)).representative (a i)))
    (hx : Spectral.At Γ (fun i => ((z i).atom (r i)).items
      (((z i).atom (r i)).representative (a i))) x) :
    LocalAt Γ z r (fun i => Sum.inl (a i))
      (fun i => ((z i).atom (r i)).injectAt (a i) (x i)) :=
  hx.throughMap (f := fun i => ((z i).atom (r i)).injectAt (a i))
    (fun i => ((z i).atom (r i)).entries_small (a i)) (fun _ => rfl)

theorem reinsert (u : ∀ i, ((z i).atom (r i)).DataGroup)
    (hu : LocalAt Γ z r (fun i => Sum.inl (a i)) u) (i : α) :
    ((z i).atom (r i)).injectAt (a i) (((z i).atom (r i)).component (a i) (u i)) = u i := by
  obtain ⟨k,_,e⟩ := hu
  exact ((z i).atom (r i)).reinsert _ _ (List.mem_iff_get.mpr ⟨k i,e i⟩)

theorem fromEntry (u : ∀ i, ((z i).atom (r i)).DataGroup)
    (hu : LocalAt Γ z r (fun i => Sum.inl (a i)) u) :
    Spectral.At Γ (fun i => ((z i).atom (r i)).items
      (((z i).atom (r i)).representative (a i)))
      (fun i => ((z i).atom (r i)).component (a i) (u i)) :=
  Spectral.At.fromMap hu (f := fun i => ((z i).atom (r i)).injectAt (a i))
    (fun i => ((z i).atom (r i)).entries_small (a i))
    (fun i => ((z i).atom (r i)).entries_unique (a i))
    (fun i => ((z i).atom (r i)).items_full _ _) (reinsert a u hu)

theorem transfer {a b : ∀ i, ((z i).atom (r i)).Address}
    {u : ∀ i, ((z i).atom (r i)).DataGroup}
    (h : LocalAt Γ z r a u)
    (e : ∀ i, ((z i).atom (r i)).table.color (a i) = ((z i).atom (r i)).table.color (b i)) :
    LocalAt Γ z r b u := by
  unfold LocalAt
  have eq := funext fun i => ((z i).atom (r i)).entries_copies _ _ (e i)
  rw [← eq]
  exact h

end LocalAt
end GI.RAM.First.Quartic.Inflation.Affine.Terminal
