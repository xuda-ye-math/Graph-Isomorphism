import Isomorphism.Enumeration.Chief.Columns.Routes
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Product
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Entries
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.LargeSearch

/-!
# Extracting independent words from an ambient motion

At a small slot, the outer action gives the source address. Its
local entry can be read at the destination since both colors agree.
At a large slot, reading the retained letters determines the word.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief.AtomRow

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule
attribute [local irreducible] GI.Vector.Affine.Frame.Chief.letterCount

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [DecidableEq P] [Nontrivial N.V] {C : N.Chief}
    (z : C.AtomRow) (w : z.table.AmbientAt)

def readRouting : z.Routing w where
  small a := z.preimage (z.representative a)
    (z.component a (w.val.base (.inl (z.source w a))))
  small_ok a := z.preimage_eq (z.representative a) _
  big := z.bigWord w
  big_ok := z.bigWord_ok w

theorem source_color (a : z.Small) :
    z.table.color (.inl (z.source w a)) = z.table.color (.inl a) :=
  congrArg Sum.inl (z.table.sources_kind w a)

end GI.Vector.Affine.Frame.Chief.AtomRow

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

set_option maxHeartbeats 1000000

private theorem generatorsAt {β : Type} {Δ : Context β} {e : β → α}
    {m : α → ℕ} {xs : ∀ i, List (Perm (m i))}
    (s : PermList Γ xs) (inc : Inclusion Γ Δ e) :
    PermList Δ (fun i => xs (e i)) := Word.weaken s inc

variable (h : Parsed Γ z r)
    (s : PermList Γ (fun i => ((z i).atom (r i)).gens.map ((z i).rowAct (r i))))
    (g : ∀ i, ((z i).atom (r i)).group)
    (w : ∀ i, ((z i).atom (r i)).table.AmbientAt)
    (hw : Motion Γ (fun i => (z i).evalCell (r i) (g i)) w)

include h hw in
private theorem readSources : SmallSources Γ z r w := by
  intro β Δ e inc a ha
  let t := fun i => (z (e i)).atom (r (e i))
  have l := h.weaken inc
  have im := hw.outer inc (fun i => Sum.inl (a i)) (l.siteSmall a ha)
  have src : Sites Δ (fun i => z (e i)) (fun i => r (e i))
      (fun i => Sum.inl ((t i).source (w (e i)) (a i))) :=
    Spectral.At.congr im fun i => (t i).outer_source (w (e i)) (a i)
  exact l.slotOf src

private theorem localEntry (a : ∀ i, ((z i).atom (r i)).Small)
    (u : ∀ i, ((z i).atom (r i)).DataGroup)
    (hu : Entry Γ (fun i => (z i).evalCell (r i) (g i)) (fun i => Sum.inl (a i)) u) :
    LocalAt Γ z r (fun i => Sum.inl (a i)) u :=
  hu

include h s in
private theorem recoverAt (a : ∀ i, ((z i).atom (r i)).Small)
    (ha : Active Γ z (fun i => (a i).val))
    (u : ∀ i, ((z i).atom (r i)).DataGroup)
    (hu : LocalAt Γ z r (fun i => Sum.inl (a i)) u) :
    Scan.Table Γ (fun i => (z i).u (((z i).atom (r i)).preimage
      (((z i).atom (r i)).representative (a i))
      (((z i).atom (r i)).component (a i) (u i))).val) :=
  h.preimage (fun i => ((z i).atom (r i)).representative (a i)) (h.transports s a ha).1
    (fun i => ((z i).atom (r i)).component (a i) (u i)) (LocalAt.fromEntry a u hu)

include h hw s in
private theorem readSmallAt (a : ∀ i, ((z i).atom (r i)).Small)
    (ha : Active Γ z (fun i => (a i).val))
    (hb : Active Γ z (fun i => (((z i).atom (r i)).source (w i) (a i)).val)) :
    Scan.Table Γ (fun i => (z i).u ((((z i).atom (r i)).readRouting (w i)).small (a i)).val) := by
  let b := fun i => ((z i).atom (r i)).source (w i) (a i)
  let u : ∀ i, ((z i).atom (r i)).DataGroup := fun i => (w i).val.base (.inl (b i))
  have raw := localEntry (z := z) (r := r) g b u
    (hw.base (here Γ) (fun i => Sum.inl (b i)) (h.siteSmall b hb))
  exact h.recoverAt s a ha u (LocalAt.transfer raw
    (fun i => ((z i).atom (r i)).source_color (w i) (a i)))

include hw in
private theorem motionAt {β : Type} {Δ : Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Motion Δ (fun i => (z (e i)).evalCell (r (e i)) (g (e i))) (fun i => w (e i)) :=
  hw.weaken inc

include h hw s in
private theorem readSmall (src : SmallSources Γ z r w) :
    SmallWords Γ z r w (fun i => ((z i).atom (r i)).readRouting (w i)) := by
  intro β Δ e inc a ha
  have sg := generatorsAt s inc
  have q := h.weaken inc
  exact q.readSmallAt sg
    (fun i => g (e i)) (fun i => w (e i)) (motionAt (z := z) (r := r) g w hw inc) a ha (src inc a ha)

include h s hw in
theorem routing :
    ∃ f : ∀ i, ((z i).atom (r i)).Routing (w i), VisibleRouting Γ z r w f := by
  have src : SmallSources Γ z r w := h.readSources g w hw
  refine ⟨fun i => ((z i).atom (r i)).readRouting (w i), h.readSmall s g w hw src, ?_, src⟩
  intro β Δ e inc j hj
  exact (h.weaken inc).bigWord (fun i => g (e i)) (fun i => w (e i))
    (motionAt (z := z) (r := r) g w hw inc) j hj

end Parsed
end GI.RAM.First.Quartic.Inflation.Affine.Terminal
