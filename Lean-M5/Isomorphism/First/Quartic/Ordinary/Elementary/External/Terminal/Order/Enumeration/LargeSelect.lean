import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Catalog
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.LargeTest

/-!
# Locating the first word for every retained tuple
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

variable (h : Parsed Γ z r) (w : ∀ i, ((z i).atom (r i)).table.AmbientAt)
    (j : ∀ i, ((z i).atom (r i)).Big)
    (hj : Active Γ z (fun i => (j i).val))
    (t : Atoms.TupleVisible Γ (fun i => ((z i).atom (r i)).labels (j i))
      (fun i => ((z i).atom (r i)).tupleAt (w i) (j i)))

include h hj t in
theorem searchBig : Scan.Table Γ (fun i => (z i).u
    (((z i).atom (r i)).bigWord (w i) (j i)).val) := by
  have hs := h.shown.layers.activeRepresentatives (fun i => (j i).val) hj
    (fun i => (z i).hd) h.shown.degree h.shown.scale (fun i => (z i).main)
  exact FirstToken.representativeTable (n := fun i => (z i).m)
    (X := fun i => (z i).C.slotFix (j i).val)
    (fun i => ((z i).atom (r i)).bigCatalog (j i))
    (fun i => ((z i).atom (r i)).bigValue (w i) (j i))
    (fun i g => (z i).u g.val) h.shown.data.degree hs
    (fun {_} {_} {e} inc g hg => (h.weaken inc).matchesBig
      (fun a => w (e a)) (fun a => j (e a)) (hj.weaken inc) (t.weaken inc) g hg)

end Parsed
end GI.RAM.First.Quartic.Inflation.Affine.Terminal
