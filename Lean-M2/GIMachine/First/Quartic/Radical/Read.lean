import GIMachine.First.Quartic.Radical.Prepare
import GIMachine.First.Affine.Upper.Split

/-!
# Access to the ordered columns of the emitted profile

An entry is delimited by its permutation count. Reading a column works
at any valid index, including when different inputs have different
degrees and different numbers of columns.
-/

namespace GI.RAM.First.Quartic.Profile

open Formula GI.Tables GI.Tables.Fixed GI.RAM.First.Affine.Upper

variable {α : Type} {Γ : Context α} {d : α → ℕ}
    {x : ∀ i, ImageTask (d i) 10}
    (s : ∀ i, Radical.State (x i) (Fixed.Quartic.exponent (d i)))
    (hn : Num Γ (fun i => (x i).b))
    (h : Word Γ (fun i => Affine.profile (s i)))

include hn h

theorem parts :
    Image.Given Γ x (fun i => (s i).base) ∧
    Word Γ (fun i => (Codec.permutation (x i).b).list.list.put (Affine.markers (s i))) :=
  Affine.Refine.split_node (U := fun i => (s i).base) hn h

theorem count : Num Γ (fun i => (s i).columns.length) := by
  apply (parts s hn h).2.headField.congr
  intro i
  exact (field_zero _ _).trans (List.length_map _)

theorem vector :
    Word Γ (fun i => ((Codec.permutation (x i).b).list.vector (s i).columns.length).put
      (fun j => Affine.visible ((s i).columns.get j).upper) ++ []) := by
  apply (parts s hn h).2.congr
  intro i
  rw [List.append_nil]
  change (Codec.permutation (x i).b).list.list.put (Affine.markers (s i)) =
    (Codec.permutation (x i).b).list.list.put
      (List.ofFn fun j => Affine.visible ((s i).columns.get j).upper)
  exact congrArg _ (List.ofFn_getElem_eq_map (s i).columns
    (fun c => Affine.visible c.upper)).symm

theorem upper (j : ∀ i, Fin (s i).columns.length)
    (hj : Num Γ (fun i => (j i).val)) :
    Image.Given Γ x (fun i => ((s i).columns.get (j i)).upper) := by
  have hrow := many_word hn ((vector s hn h).afterFields (Num.const _ 1)) hj
  exact (Restrict.before_word hrow (skip_word hn hrow)).congr
    (fun i => (skips (x i).b).record
      (fun t => Affine.visible ((s i).columns.get t).upper) [] (j i))

end GI.RAM.First.Quartic.Profile
