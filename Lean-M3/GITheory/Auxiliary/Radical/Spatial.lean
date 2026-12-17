import GITheory.Auxiliary.Radical.Rule

/-!
# Spatial implementation is exactly the shifted congruence

The regular commutant recovers a permitted residue above the given
permutation. Varying all the transported bimodule maps then detects the
target in the entire layer. No basis of the unit group is required.
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Residue

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

namespace Layer

variable {G : Type*} [Group G]
variable {L : Layer F M}

namespace Lifts

variable (S : L.Lifts G)

namespace Current

variable {S} (K : S.Current)

open Commutant

variable (s : L.Section) {a : G} {g h : L.motions}


variable [Finite M] {w : L.V} (hw : L.linear w = L.delta) (y : L.V)

theorem realize_hit (hg : K.valid a g) (hh : S.hits w a g y) :
    (K.rule s hw y).Implements a (LinearMap.mulRight F (L.image g).val) := by
  have hb : Family.obeys K.coeff (L.image (K.choose a))
      (LinearMap.mulRight F (L.image g).val) := by
    intro t ht x
    have ht' := congrArg (fun f : End F (W M) => f (x*(L.image g).val))
      (show rotate F (L.image (K.choose a)) t = rotate F (L.image g) t by
        have hx : L.image (K.choose a) =
            (L.image (K.choose a) * (L.image g)⁻¹) * L.image g :=
          (inv_mul_cancel_right _ _).symm
        have he := ((K.kernel _).mp (K.difference (K.full a) hg)).2
        rw [map_mul,map_inv] at he
        conv => lhs; rw [hx,rotate.product,rotate.fixed he ht])
    change t x*(L.image g).val = _
    refine Eq.trans ?_ ht'.symm
    change _ = rotate F (L.image g) t (x*(L.image g).val)
    rw [rotate.apply,mul_assoc,Units.mul_inv,mul_one]
  refine (K.implements s hw y a _).mpr ⟨Family.isMultiplier _,fun t x => ?_⟩
  rw [LinearMap.add_apply,map_add,LinearMap.add_apply,hb _ t.1.property]
  have he : y - S.shift w a = L.act g (-w) := (eq_sub_iff_add_eq.mpr hh).symm
  rw [he,K.maps_at s hg,rotate.apply]
  change _ + _ = _ + t.2.val (-w) (x*(L.image g).val*((L.image g)⁻¹).val)*(L.image g).val
  rw [mul_assoc,Units.mul_inv,mul_one]
  rfl

variable [IsSemisimpleRing K.coeff]

theorem detect_hit (hg : K.valid a g)
    (h : (K.rule s hw y).Implements a (LinearMap.mulRight F (L.image g).val)) :
    S.hits w a g y := by
  apply eq_sub_iff_add_eq.mp
  apply (K.actions s).ext K.rep K.rep K.faithful K.faithful
  intro ψ hψ
  obtain ⟨φ,he⟩ := ((K.maps s).bijective a).surjective ⟨ψ,hψ⟩
  change (⟨ψ,hψ⟩ : K.forms s).val (L.act g (-w)) = (⟨ψ,hψ⟩ : K.forms s).val (y - S.shift w a)
  rw [← he,K.maps_at s hg]
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := (Family.isMultiplier (F := F) (L.image g)).surjective z
  have ht := K.on_form s hw y a h φ x
  refine Eq.trans ?_ ht
  change rotate F (L.image g) (φ.val (-w)) (x*(L.image g).val) = _
  rw [rotate.apply,mul_assoc,Units.mul_inv,mul_one]
  rfl

theorem spatial_iff (i : G) : (K.rule s hw y).spatial i ↔ K.answer w y i := by
  constructor
  · rintro ⟨f,hf⟩
    have ht := K.on_base s hw y i hf
    obtain ⟨z,rfl⟩ := Family.as_unit hf.1 ht
    have hz := (Family.test_iff (C := K.coeff) z).mp ht
    obtain ⟨g,hg,rfl⟩ := K.realizes (a := i) hz
    exact ⟨g,hg,K.detect_hit s hw y hg hf⟩
  · rintro ⟨g,hg,hh⟩
    exact ⟨_,K.realize_hit s hw y hg hh⟩

theorem spatial_exact (t : L.Target) (h : K.complete w (t.moved w)) (i : G) :
    (K.rule s hw (t.moved w)).spatial i ↔ S.exact t i :=
  (K.spatial_iff s hw _ i).trans (K.answer_iff hw h i)

end Current

end Lifts

end Layer

end GI.Auxiliary.Radical
