import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Moving.Address
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.LargeSelect
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Sites

/-!
# Recovering a large-slot representative from a mixed motion

The ambient permutation maps each retained letter into its original
atom. Reading that image in the natural order implements the tuple
comparison for every candidate stationary word.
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

variable (h : Parsed Γ z r) (g : ∀ i, ((z i).atom (r i)).group)
    (w : ∀ i, ((z i).atom (r i)).table.AmbientAt)
    (hw : Motion Γ (fun i => (z i).evalCell (r i) (g i)) w)
    (j : ∀ i, ((z i).atom (r i)).Big) (hj : Active Γ z (fun i => (j i).val))

include h hw hj

theorem tupleVisible :
    Atoms.TupleVisible Γ (fun i => ((z i).atom (r i)).labels (j i))
      (fun i => ((z i).atom (r i)).tupleAt (w i) (j i)) := by
  intro β Δ e inc t ht
  let a := fun i => (z (e i)).atom (r (e i))
  let y := fun i => (⟨(t i).1,((a i).tupleAt (w (e i)) (j (e i)) (t i).1).val (t i).2⟩ :
    RetainedLetters ((a i).labels (j (e i))))
  have l := h.weaken inc
  have st := l.siteLetter (fun i => g (e i)) (fun i => j (e i)) (hj.weaken inc) t ht
  have im := hw.outer inc (fun i => (a i).letter (j (e i)) (t i)) st
  exact l.letterAt (fun i => g (e i)) (fun i => j (e i)) y
    (Spectral.At.congr im fun i => (a i).table.projection_outer (w (e i))
      ⟨j (e i),(t i).1⟩ (t i).2)

theorem bigWord : Scan.Table Γ (fun i => (z i).u
    (((z i).atom (r i)).bigWord (w i) (j i)).val) :=
  h.searchBig w j hj (h.tupleVisible g w hw j hj)

end Parsed
end GI.RAM.First.Quartic.Inflation.Affine.Terminal
