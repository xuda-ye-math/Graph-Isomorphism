import GITheory.Group.Classification.Bridge.Geck.Positive

/-!
# The opposite generators

The root reversal fixes Cartan coordinates. It exchanges the upper
and lower lengths of every root string, including strings in bad
characteristic. It therefore conjugates the upper action to the
lower one without a choice of root signs.
-/

noncomputable section
namespace GI.Simple.GeckBridge

open _root_.CFSG.Blueprint.Chevalley
open Matrix

open Geck
variable {τ : Tag} {K : Type} [Field K]

def lowerString (i : Fin τ.rank) (c : K) (v : Lattice τ) : Index (base τ) → K :=
  ∑ n ∈ Finset.range (stringDown τ i v + 1),
    (((stringUp τ i v + n).choose n : K) * c ^ n) •
      column (base τ) K (v - (n : ℤ) • Pi.single i 1)

def lowerColumn (i : Fin τ.rank) (c : K) (v : Lattice τ) : Index (base τ) → K :=
  if v = -Pi.single i 1 then column (base τ) K v
  else if v = Pi.single i 1 then column (base τ) K v + c • cartanColumn (node τ i) K +
      c ^ 2 • column (base τ) K (-Pi.single i 1)
  else lowerString i c v

theorem y_label (i : Fin τ.rank) (c : K) (v : {v // IsRoot τ v}) :
    coordinates τ K (yOp τ K i c (Finsupp.single (.inr v) 1)) = lowerColumn i c v.val := by
  simp only [yOp, Finsupp.linearCombination_single, one_smul, apply_ite (coordinates τ K),
    map_add, map_smul, map_sum, coordinates_single', coordinates_hVec, coordinates_rootVec,
    lowerColumn, lowerString]

theorem reverse_string (i : Fin τ.rank) (c : K) (v : Lattice τ) :
    flip (base τ) K (upperString i c (-v)) = lowerString i c v := by
  rw [upperString, string_up_neg, lowerString, string_down_neg, map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [map_smul, flip_column, neg_add, neg_neg, sub_eq_add_neg]

theorem reverse_column (i : Fin τ.rank) (c : K) (v : Lattice τ) :
    flip (base τ) K (upperColumn i c (-v)) = lowerColumn i c v := by
  simp only [upperColumn, apply_ite (flip (base τ) K), neg_eq_iff_eq_neg, neg_neg, map_add,
    map_smul, flip_cartan, flip_column, reverse_string, lowerColumn]

theorem y_cartan (i j : Fin τ.rank) (c : K) :
    coordinates τ K (yOp τ K i c (hVec τ K j)) =
      negative (node τ i) c (coordinates τ K (hVec τ K j)) := by
  rw [show yOp τ K i c (hVec τ K j) = hVec τ K j +
    ((τ.cartan j i).natAbs * c) • rootVec τ K (-Pi.single i 1) from by
      simp only [yOp, hVec, Finsupp.linearCombination_single, one_smul]]
  rw [map_add, map_smul, coordinates_hVec, coordinates_rootVec]
  simp only [negative, mul_apply_eq_comp, flip_cartan, positive_cartan, map_add, map_smul,
    flip_column, cartan_node, root_node, ← Int.natCast_natAbs, Int.cast_natCast]

theorem y_single (i : Fin τ.rank) (c : K) (l : Label τ) :
    coordinates τ K (yOp τ K i c (Finsupp.single l 1)) =
      negative (node τ i) c (coordinates τ K (Finsupp.single l 1)) := by
  cases l with
  | inl j => exact y_cartan i j c
  | inr v =>
    rw [y_label, coordinates_single', ← reverse_column,
      x_action i c (-v.val) ((isRoot_neg _).mpr v.property)]
    simp only [negative, mul_apply_eq_comp, flip_column]

theorem y_intertwine (i : Fin τ.rank) (c : K) (x : RootModule τ K) :
    coordinates τ K (yOp τ K i c x) = negative (node τ i) c (coordinates τ K x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single l a =>
    rw [show Finsupp.single l a = a • Finsupp.single l 1 by simp, map_smul,
      map_smul, map_smul, map_smul, y_single]

end GI.Simple.GeckBridge
end
