import GITheory.Group.Classification.Bridge.Geck.Basis

/-!
# The positive generators agree on every basis vector

At the two roots on the simple line the exceptional columns give
the result directly. On each other root string the supremum
definitions become the two internal chain lengths.
-/

noncomputable section
namespace GI.Simple.GeckBridge

open _root_.CFSG.Blueprint.Chevalley
open Matrix

open Geck
variable {τ : Tag} {K : Type} [Field K]

theorem x_cartan (i j : Fin τ.rank) (c : K) :
    coordinates τ K (xOp τ K i c (hVec τ K j)) =
      positive (node τ i) c (coordinates τ K (hVec τ K j)) := by
  rw [show xOp τ K i c (hVec τ K j) = hVec τ K j +
    ((τ.cartan j i).natAbs * c) • rootVec τ K (Pi.single i 1) from by
      simp only [xOp, hVec, Finsupp.linearCombination_single, one_smul]]
  rw [map_add, map_smul, coordinates_hVec, coordinates_rootVec, positive_cartan,
    cartan_node, root_node, ← Int.natCast_natAbs, Int.cast_natCast]

def upperString (i : Fin τ.rank) (c : K) (v : Lattice τ) : Index (base τ) → K :=
  ∑ n ∈ Finset.range (stringUp τ i v + 1),
    (((stringDown τ i v + n).choose n : K) * c ^ n) •
      column (base τ) K (v + (n : ℤ) • Pi.single i 1)

def upperColumn (i : Fin τ.rank) (c : K) (v : Lattice τ) : Index (base τ) → K :=
  if v = Pi.single i 1 then column (base τ) K v
  else if v = -Pi.single i 1 then column (base τ) K v + c • cartanColumn (node τ i) K +
      c ^ 2 • column (base τ) K (Pi.single i 1)
  else upperString i c v

theorem x_label (i : Fin τ.rank) (c : K) (v : {v // IsRoot τ v}) :
    coordinates τ K (xOp τ K i c (Finsupp.single (.inr v) 1)) = upperColumn i c v.val := by
  simp only [xOp, Finsupp.linearCombination_single, one_smul, apply_ite (coordinates τ K),
    map_add, map_smul, map_sum, coordinates_single', coordinates_hVec, coordinates_rootVec,
    upperColumn, upperString]

theorem regular_string (i : Fin τ.rank) (c : K) (j : Roots τ)
    (h : LinearIndependent ℤ ![(datum τ).root (node τ i), (datum τ).root j]) :
    upperString i c ((datum τ).root j) = rootSum (node τ i) c j := by
  rw [upperString, string_up h, string_down h, rootSum]
  simp only [root_node, natCast_zsmul]

theorem x_regular (i : Fin τ.rank) (c : K) (v : Lattice τ) (hv : IsRoot τ v)
    (hj : v ≠ Pi.single i 1) (hj' : v ≠ -Pi.single i 1) :
    upperString i c v = positive (node τ i) c (column (base τ) K v) := by
  obtain ⟨j, hjv⟩ := (isRoot_iff v).mp hv
  have hi : (node τ i).val ≠ j := by
    intro he
    exact hj (hjv.symm.trans ((congrArg (datum τ).root he.symm).trans (root_node i)))
  have hi' : (datum τ).root (node τ i) ≠ -(datum τ).root j := by
    intro he
    apply hj'
    rw [← hjv, ← root_node (τ := τ) i, he, neg_neg]
  have h := RootPairing.IsReduced.linearIndependent (datum τ) hi hi'
  have hn : j ≠ (datum τ).reflectionPerm (node τ i) (node τ i) := by
    intro he
    apply hj'
    rw [← hjv, he, root_opposite, root_node]
  rw [← hjv, regular_string i c j h, positive_column, ite_eq_right hn, add_zero]

theorem x_action (i : Fin τ.rank) (c : K) (v : Lattice τ) (hv : IsRoot τ v) :
    upperColumn i c v = positive (node τ i) c (column (base τ) K v) := by
  rw [upperColumn]
  split
  · rename_i h
    rw [h]
    exact (positive_self (node τ i) c).symm
  split
  · rename_i h
    rw [h]
    exact (positive_opposite (node τ i) c).symm
  exact x_regular i c v hv (by assumption) (by assumption)


theorem x_single (i : Fin τ.rank) (c : K) (l : Label τ) :
    coordinates τ K (xOp τ K i c (Finsupp.single l 1)) =
      positive (node τ i) c (coordinates τ K (Finsupp.single l 1)) := by
  cases l with
  | inl j => exact x_cartan i j c
  | inr v =>
    rw [x_label, coordinates_single', x_action i c v.val v.property]

theorem x_intertwine (i : Fin τ.rank) (c : K) (x : RootModule τ K) :
    coordinates τ K (xOp τ K i c x) = positive (node τ i) c (coordinates τ K x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single l a =>
    rw [show Finsupp.single l a = a • Finsupp.single l 1 by simp, map_smul,
      map_smul, map_smul, map_smul, x_single]

end GI.Simple.GeckBridge
end
