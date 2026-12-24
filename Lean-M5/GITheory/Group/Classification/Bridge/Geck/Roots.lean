import GITheory.Group.Classification.Bridge.Geck.Cartan

/-!
# The Weyl orbit and the integer labels

For this particular realisation the first component of a root pair
is exactly its label in the external model. The equality of the two
root sets follows by induction on the respective reflection systems.
The lengths of an ordinary root string then agree by their supremum
descriptions. Opposite and equal roots will use separate formulas.
-/

noncomputable section
namespace GI.Simple.GeckBridge

open _root_.CFSG.Blueprint.Chevalley
open Matrix

variable {τ : Tag}

theorem root_node (i : Fin τ.rank) :
    (datum τ).root (node τ i) = Pi.single i 1 := rfl

theorem root_opposite (j : Roots τ) :
    (datum τ).root ((datum τ).reflectionPerm j j) = -(datum τ).root j := by
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]

theorem reflect_eq (i : Fin τ.rank) (v : Lattice τ) :
    (model τ).reflection i v = reflect τ i v := by
  rw [CartanMatrix.Realisation.reflection_apply]
  change v - (v ⬝ᵥ τ.cartan i) • Pi.single i 1 = _
  rw [dotProduct_comm]
  rfl

theorem root_reflect (i : Fin τ.rank) (j : Roots τ) :
    (datum τ).root ((datum τ).reflectionPerm (node τ i) j) =
      reflect τ i ((datum τ).root j) := by
  rw [RootPairing.root_reflectionPerm, ← reflect_eq]
  rfl

theorem isRoot_of_weyl
    {w : (Lattice τ ≃ₗ[ℤ] Lattice τ) × (Lattice τ ≃ₗ[ℤ] Lattice τ)}
    (hw : w ∈ (model τ).weylGroup) {v : Lattice τ} (hv : IsRoot τ v) : IsRoot τ (w.1 v) := by
  induction hw using CartanMatrix.Realisation.weylGroup.induction generalizing v with
  | mem i =>
    change IsRoot τ ((model τ).reflection i v)
    rw [reflect_eq]
    exact .reflect i hv
  | one => exact hv
  | mul _ _ _ _ hx hy => exact hx (hy hv)

theorem isRoot_root (j : Roots τ) : IsRoot τ ((datum τ).root j) := by
  obtain ⟨v, h⟩ := j
  obtain ⟨w, hw, i, rfl⟩ := h
  exact isRoot_of_weyl hw (.basis i)

theorem isRoot_iff (v : Lattice τ) : IsRoot τ v ↔ v ∈ Set.range (datum τ).root := by
  constructor
  · intro h
    induction h with
    | basis j => exact ⟨node τ j, root_node j⟩
    | reflect i _ ih =>
      obtain ⟨j, rfl⟩ := ih
      exact ⟨_, root_reflect i j⟩
  · rintro ⟨j, rfl⟩
    exact isRoot_root j

def rootEquiv (τ : Tag) : Roots τ ≃ {v // IsRoot τ v} :=
  Equiv.ofBijective (fun j => ⟨(datum τ).root j, isRoot_root j⟩) <| by
    constructor
    · intro j k h
      exact (datum τ).root.injective (congrArg Subtype.val h)
    · intro v
      obtain ⟨j, hj⟩ := (isRoot_iff v.val).mp v.property
      exact ⟨j, Subtype.ext hj⟩

theorem rootEquiv_val (j : Roots τ) : (rootEquiv τ j).val = (datum τ).root j := rfl

def labels (τ : Tag) : Geck.Index (base τ) ≃ Label τ :=
  Equiv.sumCongr (node τ).symm (rootEquiv τ)

theorem labels_node (i : Fin τ.rank) : labels τ (.inl (node τ i)) = .inl i := by
  simp [labels]

theorem labels_root (j : Roots τ) : labels τ (.inr j) = .inr (rootEquiv τ j) := rfl

theorem string_up {i : Fin τ.rank} {j : Roots τ}
    (h : LinearIndependent ℤ ![(datum τ).root (node τ i), (datum τ).root j]) :
    stringUp τ i ((datum τ).root j) = (datum τ).chainTopCoeff (node τ i) j := by
  rw [RootPairing.chainTopCoeff_eq_sSup h]
  simp only [stringUp, isRoot_iff, root_node, natCast_zsmul]

theorem string_down {i : Fin τ.rank} {j : Roots τ}
    (h : LinearIndependent ℤ ![(datum τ).root (node τ i), (datum τ).root j]) :
    stringDown τ i ((datum τ).root j) = (datum τ).chainBotCoeff (node τ i) j := by
  rw [RootPairing.chainBotCoeff_eq_sSup h]
  simp only [stringDown, isRoot_iff, root_node, natCast_zsmul]

end GI.Simple.GeckBridge
end
