import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Entries
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Product
import Isomorphism.First.Enumeration.Mixed.Atoms.Transition

/-!
# Local multipliers of subgroup elements on the moving positions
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
    (u : ∀ i, ((z i).atom (r i)).subgroup)
    (hu : Scan.Table Γ (fun i => (z i).rowAct (r i) (u i).val))
    (a : ∀ i, ((z i).atom (r i)).Small) (ha : Active Γ z (fun i => (a i).val))
include h hu ha

theorem previousActive :
    Active Γ z (fun i => (((z i).atom (r i)).previousSlot (u i) (a i)).val) := by
  have v : Scan.Table Γ (fun i => (z i).u (u i).val.val⁻¹) := by
    apply Word.congr (hu.inv h.shown.data.degree)
    exact fun i => congrArg (Codec.permutation _).put (map_inv (z i).u _).symm
  have k := h.shown.layers.activePerm _ ha (fun i => (u i).val.val⁻¹) v
  apply Spectral.At.congr k
  intro i
  rw [map_inv]
  rfl

include s

theorem loopWord : Scan.Table Γ (fun i => (z i).u
    (((z i).atom (r i)).orbitWord (u i) (a i)).val) := by
  let t := fun i => (z i).atom (r i)
  let b := fun i => (t i).split.moving (u i).val (a i)
  have hb := h.shown.layers.activePerm _ ha (fun i => (u i).val.val) hu
  have l := (h.transports s a ha).2
  have k := (h.transports s b hb).2
  have n := h.shown.data.degree
  apply Word.congr ((k.mul hu n).mul (l.inv n) n)
  intro i
  dsimp only
  rw [Frame.Chief.AtomRow.orbitWord_value]
  change _ = (Codec.permutation _).put ((z i).rowAct (r i)
    ((t i).orbit.transport (b i) * (u i).val * ((t i).orbit.transport (a i))⁻¹))
  rw [map_mul,map_mul,map_inv]

theorem multiplierEntry :
    LocalAt Γ z r (fun i => Sum.inl (a i))
      (fun i => ((z i).atom (r i)).multiplier (u i) (a i)) := by
  let t := fun i => (z i).atom (r i)
  let b := fun i => (t i).representative (a i)
  let l := fun i => (t i).localLoop (u i) (a i)
  have hb := (h.transports s a ha).1
  exact LocalAt.toEntry (z := z) (r := r) a (fun i => ((t i).smallGroup (b i)).read (l i))
    (h.readSlot b hb _ (fun i => (t i).orbitWord (u i) (a i)) (h.loopWord s u hu a ha)
      (fun i => (t i).smallToken_read (b i) (l i)))

theorem baseSmall :
    LocalAt Γ z r (fun i => Sum.inl (a i))
      (fun i => ((z i).atom (r i)).baseValue (u i) (.inl (a i))) := by
  let b := fun i => ((z i).atom (r i)).previousSlot (u i) (a i)
  have k := h.multiplierEntry s u hu b (h.previousActive u hu a ha)
  exact LocalAt.transfer (b := fun i => Sum.inl (a i)) k
    (fun i => ((z i).atom (r i)).previous_color (u i) (a i))

end Parsed
end GI.RAM.First.Quartic.Inflation.Affine.Terminal
