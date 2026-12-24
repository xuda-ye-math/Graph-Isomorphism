import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Entries
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Product

/-!
# Identity and multiplication in the local groups on small positions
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

theorem itemOne :
    Spectral.At Γ (fun i => ((z i).atom (r i)).items (a i)) (fun _ => 1) := by
  apply h.readSlot a ha (fun _ => 1) (fun _ => 1) _ (fun i =>
    ((z i).atom (r i)).smallToken_one (a i))
  apply Word.congr (Scan.Table.identity h.shown.data.degree)
  exact fun i => congrArg (Codec.permutation _).put (map_one (z i).u).symm

theorem itemMul (x y : ∀ i, ((z i).atom (r i)).SlotValue (a i))
    (hx : Spectral.At Γ (fun i => ((z i).atom (r i)).items (a i)) x)
    (hy : Spectral.At Γ (fun i => ((z i).atom (r i)).items (a i)) y) :
    Spectral.At Γ (fun i => ((z i).atom (r i)).items (a i)) (fun i => x i * y i) := by
  let f := fun i => ((z i).atom (r i)).preimage (a i)
  refine h.readSlot a ha _ (fun i => f i (x i) * f i (y i)) ?_ ?_
  · apply Word.congr ((h.preimage a ha x hx).mul (h.preimage a ha y hy) h.shown.data.degree)
    exact fun i => congrArg (Codec.permutation _).put
      (map_mul (z i).u (f i (x i)).val (f i (y i)).val).symm
  exact fun i => ((z i).atom (r i)).smallToken_mul (a i)
    (((z i).atom (r i)).preimage_eq (a i) (x i)) (((z i).atom (r i)).preimage_eq (a i) (y i))

variable (s : PermList Γ (fun i => ((z i).atom (r i)).gens.map ((z i).rowAct (r i))))
include s

theorem sizeSmall :
    Num Γ (fun i => (((z i).atom (r i)).localEntries (.inl (a i))).length) := by
  have v := (h.transports s a ha).1
  apply (h.items _ v).count.congr
  intro i
  rw [Frame.Chief.AtomRow.entries_small,List.length_map]

theorem oneSmall :
    LocalAt Γ z r (fun i => Sum.inl (a i)) (fun _ => 1) := by
  have v := (h.transports s a ha).1
  exact Spectral.At.congr (LocalAt.toEntry (z := z) (r := r) a (fun _ => 1) (h.itemOne _ v))
    fun _ => map_one _

theorem mulSmall (x y : ∀ i, ((z i).atom (r i)).DataGroup)
    (hx : LocalAt Γ z r (fun i => Sum.inl (a i)) x)
    (hy : LocalAt Γ z r (fun i => Sum.inl (a i)) y) :
    LocalAt Γ z r (fun i => Sum.inl (a i)) (fun i => x i * y i) := by
  let t := fun i => (z i).atom (r i)
  let c := fun i => (t i).component (a i)
  have v := (h.transports s a ha).1
  have b := h.itemMul _ v (fun i => c i (x i)) (fun i => c i (y i))
    (LocalAt.fromEntry a x hx) (LocalAt.fromEntry a y hy)
  apply Spectral.At.congr (LocalAt.toEntry (z := z) (r := r) a _ b)
  exact fun i => (map_mul ((t i).injectAt (a i)) _ _).trans
    (congrArg₂ (· * ·) (LocalAt.reinsert a x hx i) (LocalAt.reinsert a y hy i))

end Parsed
end GI.RAM.First.Quartic.Inflation.Affine.Terminal
