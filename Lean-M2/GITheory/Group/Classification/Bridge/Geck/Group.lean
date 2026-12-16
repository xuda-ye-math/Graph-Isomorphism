import GITheory.Group.Classification.Bridge.Geck.Negative
import GITheory.Group.Classification.Bridge.Exceptional.ChangeField

/-!
# The adjoint groups are isomorphic

It suffices to transport the defining sets of generators in the
ambient general linear groups. The reverse implication also proves
that each listed external endomorphism is a unit, since it acquires
the inverse of the corresponding Geck transformation.
-/

noncomputable section
namespace GI.Simple.GeckBridge

open _root_.CFSG.Blueprint.Chevalley
open Matrix

open Geck
variable {τ : Tag} {K : Type} [Field K]

def ambient (τ : Tag) (K : Type) [Field K] :
    ModGL τ K ≃* ((Index (base τ) → K) ≃ₗ[K] (Index (base τ) → K)) :=
  conjugateGL (coordinates τ K)

theorem ambient_apply (g : ModGL τ K) (x : RootModule τ K) :
    ambient τ K g (coordinates τ K x) = coordinates τ K (g.val x) :=
  conjugateGL_apply (coordinates τ K) g x

theorem ambient_x (g : ModGL τ K) (i : Fin τ.rank) (c : K) :
    ambient τ K g = positive (node τ i) c ↔ g.val = xOp τ K i c := by
  constructor
  · intro hg
    apply LinearMap.ext
    intro x
    apply (coordinates τ K).injective
    rw [← ambient_apply, hg, x_intertwine]
  · intro hg
    apply LinearEquiv.ext
    intro y
    obtain ⟨x, rfl⟩ := (coordinates τ K).surjective y
    rw [ambient_apply, hg, x_intertwine]

theorem ambient_y (g : ModGL τ K) (i : Fin τ.rank) (c : K) :
    ambient τ K g = negative (node τ i) c ↔ g.val = yOp τ K i c := by
  constructor
  · intro hg
    apply LinearMap.ext
    intro x
    apply (coordinates τ K).injective
    rw [← ambient_apply, hg, y_intertwine]
  · intro hg
    apply LinearEquiv.ext
    intro y
    obtain ⟨x, rfl⟩ := (coordinates τ K).surjective y
    rw [ambient_apply, hg, y_intertwine]

theorem map_group (τ : Tag) (K : Type) [Field K] :
    (adjointGroup τ K).map (ambient τ K).toMonoidHom = group (base τ) K := by
  rw [adjointGroup, group, MonoidHom.map_closure]
  congr 1
  ext g
  constructor
  · rintro ⟨g, ⟨i, c, h⟩, rfl⟩
    exact ⟨node τ i, c, h.imp (ambient_x g i c).mpr (ambient_y g i c).mpr⟩
  · rintro ⟨j, c, h⟩
    obtain ⟨i, rfl⟩ := (node τ).surjective j
    obtain ⟨f, rfl⟩ := (ambient τ K).surjective g
    exact ⟨f, ⟨i, c, h.imp (ambient_x f i c).mp (ambient_y f i c).mp⟩, rfl⟩

def equiv (τ : Tag) (K : Type) [Field K] :
    adjointGroup τ K ≃* group (base τ) K :=
  ((ambient τ K).subgroupMap _).trans (MulEquiv.subgroupCongr (map_group τ K))

theorem equiv_apply (g : adjointGroup τ K) (x : RootModule τ K) :
    (equiv τ K g).val (coordinates τ K x) = coordinates τ K (g.val.val x) :=
  ambient_apply g.val x

end GI.Simple.GeckBridge
end
