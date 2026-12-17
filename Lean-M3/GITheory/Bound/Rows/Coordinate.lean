import GITheory.Bound.Rows.Location
import GITheory.Group.Services.Factors
import GITheory.Group.Simple.Conjugation

/-!
# The coordinates of a simple power in the ambient group

Conjugation in the ambient group sends each coordinate to the one
determined by the permutation of factors. Its inverse transports
the whole coordinate back, so the transport statement is exact.
-/

namespace GI.Faithful.Rows

open GI.Simple Subgroup

variable {G T ι : Type*} [Group G] [Group T] {E : Subgroup G}
    (e : E ≃* (ι → T))

def value : (ι → T) →* G := E.subtype.comp e.symm.toMonoidHom

theorem value_injective : Function.Injective (value e) :=
  E.subtype_injective.comp e.symm.injective

def component (i : ι) := (factor T i).map (value e)

theorem component_le (i : ι) : component e i ≤ E :=
  map_le_iff_le_comap.mpr fun x _ => (e.symm x).property

noncomputable def identify (i : ι) : component e i ≃* T :=
  ((factor T i).equivMapOfInjective (value e) (value_injective e)).symm.trans (factorEquiv T i)

instance simple [IsSimpleGroup T] (i : ι) : IsSimpleGroup (component e i) :=
  (identify e i).isSimpleGroup

instance perfect [Group.IsPerfect T] (i : ι) : Group.IsPerfect (component e i) :=
  Group.IsPerfect.ofSurjective (f := (identify e i).symm.toMonoidHom) (identify e i).symm.surjective

theorem normalized (i : ι) : E ≤ normalizer (component e i) := by
  rw [le_normalizer_iff]
  intro x hx y hy
  obtain ⟨y,hy,rfl⟩ := hy
  obtain ⟨u,hu⟩ := e.symm.surjective ⟨x,hx⟩
  have h : value e u = x := congrArg Subtype.val hu
  exact ⟨u*y*u⁻¹,(inferInstance : (factor T i).Normal).conj_mem _ hy _,
    by rw [map_mul,map_mul,map_inv,h]⟩

variable [E.Normal]

theorem transport (g : G) (x : ι → T) :
    value e (conjugation e g x) = g * value e x * g⁻¹ := by
  simp only [value,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,conjugation_apply,
    MulEquiv.symm_apply_apply]
  rfl

theorem moved (g : G) {i j : ι} (h : Moves (conjugation e g) i j) (x : G)
    (hx : x ∈ component e j) : ∃ y ∈ component e i, g * y * g⁻¹ = x := by
  obtain ⟨v,hv,rfl⟩ := hx
  obtain ⟨u,rfl⟩ := (conjugation e g).surjective v
  exact ⟨value e u,⟨u,(h u).mpr hv,rfl⟩,(transport e g u).symm⟩

variable [IsSimpleGroup T] [Group.IsPerfect T]
    {I : Type*} (A : I → Subgroup G)
    (hc : ∀ i j : I, i ≠ j → ⁅A i,A j⁆ = ⊥) (hs : E ≤ ⨆ i, A i)

include hc hs in
theorem located (i : ι) : ∃! j, component e i ≤ A j :=
  unique_location A hc (component_le e i) (normalized e i) ((component_le e i).trans hs)

end GI.Faithful.Rows
