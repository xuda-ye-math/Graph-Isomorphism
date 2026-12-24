import GITheory.Group.Classification.Bridge.Geck.Roots
import GITheory.Group.Classification.Bridge.Geck.Columns

/-!
# A common basis for the two adjoint actions

Reindexing sends a finitely supported coordinate vector to the full
list of coordinates. The two bases consist of the Cartan vectors and
the root vectors. A label outside the root set represents zero on
both sides.
-/

noncomputable section
namespace GI.Simple.GeckBridge

open _root_.CFSG.Blueprint.Chevalley
open Matrix

open Geck
open scoped Classical
variable {τ : Tag} {K : Type} [Field K]

def coordinates (τ : Tag) (K : Type) [Field K] :
    RootModule τ K ≃ₗ[K] (Index (base τ) → K) :=
  (Finsupp.domLCongr (labels τ).symm).trans (Finsupp.linearEquivFunOnFinite K K _)

theorem coordinates_apply (x : RootModule τ K) (j : Index (base τ)) :
    coordinates τ K x j = x (labels τ j) := by
  rfl

theorem coordinates_hVec (i : Fin τ.rank) :
    coordinates τ K (hVec τ K i) = cartanColumn (node τ i) K := by
  funext r
  rw [coordinates_apply, hVec, Finsupp.single_apply]
  cases r with
  | inl j =>
    obtain ⟨k, rfl⟩ := (node τ).surjective j
    simp [labels_node, cartanColumn, eq_comm]
  | inr j => simp [labels_root, cartanColumn]

theorem coordinates_rootVec (v : Lattice τ) :
    coordinates τ K (rootVec τ K v) = column (base τ) K v := by
  funext r
  rw [coordinates_apply, rootVec]
  split
  · rename_i h
    rw [Finsupp.single_apply]
    cases r with
    | inl j =>
      obtain ⟨k, rfl⟩ := (node τ).surjective j
      simp [labels_node, column]
    | inr j =>
      simp only [labels_root, Sum.inr.injEq, Subtype.ext_iff, rootEquiv_val, column, eq_comm]
  · rename_i h
    rw [Finsupp.zero_apply]
    cases r with
    | inl => rfl
    | inr j =>
      have hn : (datum τ).root j ≠ v := fun hv => h ((isRoot_iff v).mpr ⟨j, hv⟩)
      rw [column, ite_eq_right hn]

theorem coordinates_single (j : Roots τ) :
    coordinates τ K (Finsupp.single (.inr (rootEquiv τ j)) 1) =
      column (base τ) K ((datum τ).root j) := by
  have he := coordinates_rootVec (K := K) ((datum τ).root j)
  rw [rootVec, dite_eq_left (isRoot_root j)] at he
  exact he

theorem coordinates_single' (v : {v // IsRoot τ v}) :
    coordinates τ K (Finsupp.single (.inr v) 1) = column (base τ) K v.val := by
  obtain ⟨j, rfl⟩ := (rootEquiv τ).surjective v
  exact coordinates_single j

theorem isRoot_neg (v : Lattice τ) : IsRoot τ (-v) ↔ IsRoot τ v := by
  rw [isRoot_iff, isRoot_iff, RootPairing.neg_mem_range_root_iff]

theorem string_up_neg (i : Fin τ.rank) (v : Lattice τ) :
    stringUp τ i (-v) = stringDown τ i v := by
  unfold stringUp stringDown
  congr 1
  ext n
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← isRoot_neg (v - _), neg_sub, sub_eq_neg_add]

theorem string_down_neg (i : Fin τ.rank) (v : Lattice τ) :
    stringDown τ i (-v) = stringUp τ i v := by
  rw [← string_up_neg, neg_neg]

end GI.Simple.GeckBridge
end
