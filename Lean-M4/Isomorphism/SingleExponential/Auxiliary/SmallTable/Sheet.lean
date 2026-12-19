import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Frontier.Board
import GIMachine.First.Affine.Upper.SliceWord
import GIReduce.Table.Label.Induced

/-!
# Reading a table on the compressed generators of a place

One packet carries the row count, the paired generator columns and all
cells. The packet of the orbit of a row is computed from it, in the
order of the roster used by the induced program.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.SmallTable

open Formula First First.Image GI.Faithful GI.Tables GI.Tables.Fixed
open GI.Quartic.TableRAM.Primitive.Labelled.Subsets (Place)
open GI.RAM.First.Affine.Upper (Slice)

/-- The packet of a table on the compressed generators of a place. -/
abbrev sheet (z : Place) {n : ℕ} (τ : RightAction z.H (Fin n)) (c : Cells z.H n) :
    Tables.Packet :=
  Slice.table z.base τ c

variable {α : Type} {Γ : Formula.Context α} {z : α → Place} {n : α → ℕ}
    {τ : ∀ i, RightAction (z i).H (Fin (n i))} {c : ∀ i, Cells (z i).H (n i)}
    (h : Word Γ (fun i => (sheet (z i) (τ i) (c i)).encode))

include h

theorem sheet_rows : Num Γ n :=
  Restrict.rows_num (t := fun i => sheet (z i) (τ i) (c i)) h

theorem sheet_motion :
    Scan.Batch Γ (fun i => (z i).base.gens.map ((z i).base.action.prod (τ i).toPerm)) :=
  Restrict.columns_word (t := fun i => sheet (z i) (τ i) (c i)) h

theorem sheet_cell {j k : ∀ i, Fin (n i)} (hj : Num Γ (fun i => (j i).val))
    (hk : Num Γ (fun i => (k i).val)) :
    Word Γ (fun i => (z i).wire (c i (j i) (k i))) :=
  Restrict.select_word (t := fun i => sheet (z i) (τ i) (c i)) h hj hk

theorem sheet_slice (j : ∀ i, Fin (n i)) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => (sheet (z i) (Label.Orbit.roster (z i).S (τ i) (j i)).action
      (Label.Orbit.cells (z i).S (τ i) (c i) (j i))).encode) :=
  (Slice.word (y := fun i => Slice.ofCells (z i).base (τ i) (c i) (j i)) h hj).congr
    (fun i => Slice.output_eq (z i).base (τ i) (c i) (j i))

end GI.RAM.Auxiliary.SingleExponential.SmallTable
