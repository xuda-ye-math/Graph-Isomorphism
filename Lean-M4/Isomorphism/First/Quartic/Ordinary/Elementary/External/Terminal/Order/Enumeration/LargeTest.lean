import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Parsed
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.LargeWord
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Tuple

/-!
# Comparing representatives at a large slot

The table for the natural action gives the signs and membership
patterns. Projection of the mixed action supplies the tuple of
permutations required on the large atoms.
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

include h hj t

theorem matchesBig (g : ∀ i, (z i).C.slotFix (j i).val)
    (hg : Scan.Table Γ (fun i => (z i).u (g i).val)) :
    Num Γ (fun i => bit (((z i).atom (r i)).token (j i).val
      (((z i).atom (r i)).compressed (j i)) (g i) =
        some (((z i).atom (r i)).bigValue (w i) (j i)))) := by
  let a := fun i => (j i).val
  let hl := fun i => ((z i).atom (r i)).compressed (j i)
  have p := h.table (here Γ) a hj hl
  have f := h.natural a hj hl g hg
  exact (bit_and (p.preserves f) (p.testsTuple (t := fun i =>
    ((z i).atom (r i)).tupleAt (w i) (j i)) t f)).congr fun i =>
      congrArg bit (propext (((z i).atom (r i)).bigWord_test (w i) (j i) (g i)).symm)

end Parsed
end GI.RAM.First.Quartic.Inflation.Affine.Terminal
