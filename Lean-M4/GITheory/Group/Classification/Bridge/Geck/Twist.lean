import GITheory.Group.Classification.Bridge.Geck.Group
import GITheory.Group.Classification.Bridge.Geck.Diagram

/-!
# Intertwining the diagram and field operations

Apply the field map to the coefficients and then permute the labels.
In the Geck coordinates this is exactly the diagram action. The
identity holds on every vector, so it commutes with conjugation of
the complete adjoint group.
-/

noncomputable section
namespace GI.Simple.GeckBridge

open _root_.CFSG.Blueprint.Chevalley
open Matrix

variable (t : TwistTag) {K : Type} [Field K] (β : K ≃+* K)

def transport (x : RootModule t.tag K) : RootModule t.tag K :=
  (diagramMap t K).val (Finsupp.mapRange β.toRingHom β.toRingHom.map_zero x)

theorem transport_apply (x : RootModule t.tag K) (l : Label t.tag) :
    transport t β x (labelPerm t.perm t.cartan_perm l) = β (x l) := by
  change β (x ((labelPerm t.perm t.cartan_perm).symm (labelPerm t.perm t.cartan_perm l))) = _
  rw [Equiv.symm_apply_apply]

theorem labels_diagram (j : Roots t.tag) :
    labels t.tag (.inr ((diagram t).root j)) =
      labelPerm t.perm t.cartan_perm (labels t.tag (.inr j)) := rfl

theorem coordinates_transport (x : RootModule t.tag K) :
    coordinates t.tag K (transport t β x) =
      (diagram t).action β (coordinates t.tag K x) := by
  funext j
  cases j with
  | inl i =>
    obtain ⟨u, rfl⟩ := (diagram t).base.surjective i
    obtain ⟨k, rfl⟩ := (node t.tag).surjective u
    rw [Geck.Diagram.action_left, diagram_node, coordinates_apply, coordinates_apply,
      labels_node, labels_node]
    exact transport_apply t β x (.inl k)
  | inr i =>
    obtain ⟨u, rfl⟩ := (diagram t).root.surjective i
    rw [Geck.Diagram.action_right, coordinates_apply, coordinates_apply,
      labels_diagram, transport_apply]

theorem transport_surjective : Function.Surjective (transport t β) := by
  intro y
  obtain ⟨x, hx⟩ := ((diagram t).action β).surjective (coordinates t.tag K y)
  obtain ⟨u, rfl⟩ := (coordinates t.tag K).surjective x
  exact ⟨u, (coordinates t.tag K).injective ((coordinates_transport t β u).trans hx)⟩

theorem twist_on_vector (g : ModGL t.tag K) (x : RootModule t.tag K) :
    (twistHom t K β.toRingHom g).val (transport t β x) = transport t β (g.val x) := by
  have hi (v : RootModule t.tag K) : ((diagramMap t K)⁻¹).val ((diagramMap t K).val v) = v := by
    change ((diagramMap t K)⁻¹ * diagramMap t K).val v = v
    rw [inv_mul_cancel]
    rfl
  rw [coe_twistHom, transport, transport, mul_apply_eq_comp, mul_apply_eq_comp, hi,
    entrywise_apply_mapRange]

theorem intertwine (t : TwistTag) {K : Type} [Field K] [Finite K] (β : K ≃+* K)
    (g : adjointGroup t.tag K) :
    twistHom t K β.toRingHom g.val =
      ((equiv t.tag K).symm ((diagram t).twist β (equiv t.tag K g))).val := by
  apply Units.ext
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := transport_surjective t β y
  rw [twist_on_vector]
  apply (coordinates t.tag K).injective
  rw [coordinates_transport, ← equiv_apply g, ← equiv_apply, MulEquiv.apply_symm_apply,
    coordinates_transport]
  exact (diagram t).twist_spec β (equiv t.tag K g) _

end GI.Simple.GeckBridge
end
