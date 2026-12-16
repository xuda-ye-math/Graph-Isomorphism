import GITheory.Group.Height.Outer.Opposite.Action

/-!
# The exact kernel on the subgroup of paired restrictions

Both restrictions transport the same element of the common normalizer.
The subgroup of such simultaneous conjugations is precisely the kernel
of the outer projection in paired coordinates.
-/

namespace GI.Height.OuterBudget.Opposite

open Subgroup GI.Simple

variable {G : Type*} [Group G] (U V : Subgroup G)

def innerPair : common U V →* pair U V :=
  (MulAut.conj.comp (common U V).subtype).codRestrict (pair U V) fun h =>
    (mem_pair _ _ _).mpr ⟨mem_normalizer_iff_map_conj_eq.mp h.property.1,
      mem_normalizer_iff_map_conj_eq.mp h.property.2⟩

def joint : common U V →* localNormalizer U V × localNormalizer V U :=
  (coordinates U V).comp (innerPair U V)

theorem joint_left (h : common U V) (x : U) :
    ((joint U V h).1.val x).val = h.val * x.val * h.val⁻¹ := rfl

theorem joint_right (h : common U V) (x : V) :
    ((joint U V h).2.val x).val = h.val * x.val * h.val⁻¹ := rfl

theorem simultaneous (a : pair U V) (h : common U V) :
    coordinates U V a * joint U V h * (coordinates U V a)⁻¹ =
      joint U V (onCommon U V a h) := by
  change coordinates U V a * coordinates U V (innerPair U V h) * (coordinates U V a)⁻¹ =
    coordinates U V (innerPair U V (onCommon U V a h))
  rw [← map_inv,← map_mul,← map_mul]
  apply congrArg (coordinates U V)
  apply Subtype.ext
  change a.val * MulAut.conj h.val * a.val⁻¹ = MulAut.conj (a.val h.val)
  rw [mul_inv_eq_iff_eq_mul]
  ext x
  simp only [MulAut.mul_apply,MulAut.conj_apply,map_mul,map_inv]

theorem project_kernel : (project U V).ker = (innerPair U V).range := by
  ext a
  rw [MonoidHom.mem_ker]
  change QuotientGroup.mk a.val = (1 : Outer G) ↔ _
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨t,he⟩
    have ht : MulAut.conj t ∈ pair U V := he.symm ▸ a.property
    obtain ⟨hu,hv⟩ := (mem_pair U V _).mp ht
    exact ⟨⟨t,mem_normalizer_iff_map_conj_eq.mpr hu,mem_normalizer_iff_map_conj_eq.mpr hv⟩,
      Subtype.ext he⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t.val,rfl⟩

variable {U V}

theorem coordinate_quotient (gen : U ⊔ V = ⊤)
    (norm : ∀ a : MulAut G, ∃ t : G, MulAut.conj t * a ∈ pair U V) :
    ∃ f : (coordinates U V).range →* Outer G, Function.Surjective f ∧
      (∀ a : pair U V, f ((coordinates U V).rangeRestrict a) = project U V a) ∧
      (∀ z, f z = 1 ↔ z.val ∈ (joint U V).range) := by
  let e := MulEquiv.ofBijective (coordinates U V).rangeRestrict
    ⟨fun _ _ h => coordinates_injective gen (congrArg Subtype.val h),
      (coordinates U V).rangeRestrict_surjective⟩
  let f := (project U V).comp e.symm.toMonoidHom
  have he (a : pair U V) : f (e a) = project U V a :=
    congrArg (project U V) (e.symm_apply_apply a)
  refine ⟨f,(project_onto norm).comp e.symm.surjective,he,?_⟩
  intro z
  obtain ⟨a,rfl⟩ := e.surjective z
  rw [he,← MonoidHom.mem_ker,project_kernel]
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨h,rfl⟩
  · rintro ⟨h,hh⟩
    exact ⟨h,coordinates_injective gen hh⟩

theorem outer_order [Finite G] (gen : U ⊔ V = ⊤)
    (norm : ∀ a : MulAut G, ∃ t : G, MulAut.conj t * a ∈ pair U V) :
    Nat.card (Outer G) * Nat.card (innerPair U V).range ≤
      Nat.card (localNormalizer U V) * Nat.card (localNormalizer V U) := by
  have he := (project U V).ker.index_mul_card
  rw [index_ker,MonoidHom.range_eq_top.mpr (project_onto norm),card_top,project_kernel] at he
  rw [he,← Nat.card_prod]
  exact Nat.card_le_card_of_injective _ (coordinates_injective gen)

end GI.Height.OuterBudget.Opposite
