import GITheory.Auxiliary.Radical.Restriction
import GITheory.Auxiliary.Residue.Conjugation

/-!
# Transport of bimodule maps under matched lifts

Changing either representative of a label gives the same translated
map. This uses the coefficient identity in the kernel and requires
no equivariant choice of lifts.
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

variable (s : L.Section) {a : G} {g h : L.motions}

variable (φ : K.forms s)

theorem pre_apply (c : K.coeff) (v : L.V) (x : W M) :
    φ.val ((K.actions s).left c v) x = φ.val v (x*c.val) :=
  φ.property.1 c v x

theorem post_apply (c : K.coeff) (v : L.V) (x : W M) :
    φ.val ((K.actions s).post c v) x = φ.val v x * c.val :=
  φ.property.2 c v x

theorem shift_mem [Finite M] {w : L.V} (hw : L.linear w = L.delta) (b : G) :
    φ.val (S.shift w b) ∈ Commutant.algebra K.coeff := by
  apply (Commutant.criterion _).mpr
  intro x c hc
  let t : K.coeff := ⟨c,hc⟩
  have he : (K.actions s).left t (S.shift w b) = (K.actions s).post t (S.shift w b) :=
    S.central w hw s b (K.embed t)
  rw [← K.pre_apply s φ t,he,K.post_apply]

def transport (g : L.motions) : End F (L.V →ₗ[F] End F (W M)) :=
  (LinearMap.llcomp F _ _ _ (rotate F (L.image g))).comp
    ((LinearMap.llcomp F _ _ _).flip (L.act g⁻¹))

theorem transport_apply (g : L.motions) (ψ : L.V →ₗ[F] End F (W M)) (v : L.V) :
    transport g ψ v = rotate F (L.image g) (ψ (L.act g⁻¹ v)) := rfl

theorem transport_mul (g h : L.motions) (ψ : L.V →ₗ[F] End F (W M)) :
    transport (g*h) ψ = transport h (transport g ψ) := by
  apply LinearMap.ext
  intro v
  rw [transport_apply,transport_apply,transport_apply,map_mul,rotate.product,mul_inv_rev,
    L.act_mul]

theorem stable (hg : K.valid a g) : transport g φ.val ∈ K.forms s := by
  constructor
  · intro c v x
    rw [transport_apply,transport_apply,rotate.apply,rotate.apply,K.act_left s (K.inv hg),
      K.pre_apply]
    let d := ((K.normal (K.inv hg)).inverse.change c)
    have hd : d.val = (L.image g).val*c.val*((L.image g)⁻¹).val := by
      change ((L.image g⁻¹)⁻¹).val * c.val * (L.image g⁻¹).val = _
      rw [map_inv,inv_inv]
    rw [hd,K.rep_op]
    simp only [mul_assoc,Units.inv_mul_cancel_left]
  · intro c v x
    rw [transport_apply,transport_apply,rotate.apply,rotate.apply,K.act_post s (K.inv hg),
      K.post_apply,K.rep_op]
    have hd : ((K.normal (K.inv hg)).inverse.change c).val =
        (L.image g).val*c.val*((L.image g)⁻¹).val := by
      change ((L.image g⁻¹)⁻¹).val * c.val * (L.image g⁻¹).val = _
      rw [map_inv,inv_inv]
    rw [hd]
    simp only [mul_assoc,Units.inv_mul,mul_one]

theorem trivial (hg : K.valid 1 g) : transport g φ.val = φ.val := by
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro x
  let c : K.coeff := ⟨(L.image g).val,((K.kernel _).mp hg).2⟩
  have he := K.kernel_clear s hg (L.act g⁻¹ v)
  rw [← L.act_mul,inv_mul_cancel,L.act_one] at he
  have hh := congrArg (fun y => φ.val y (x*((L.image g)⁻¹).val)) he
  change φ.val ((K.actions s).left c v) _ = φ.val ((K.actions s).post c _) _ at hh
  rw [K.pre_apply,K.post_apply] at hh
  have e : x*((L.image g)⁻¹).val*c.val = x := by
    rw [mul_assoc,show c.val = (L.image g).val from rfl,Units.inv_mul,mul_one]
  rw [e] at hh
  exact hh.symm

theorem independent (hg : K.valid a g) (hh : K.valid a h) :
    transport g φ.val = transport h φ.val := by
  have ht := transport_mul (g*h⁻¹) h φ.val
  rwa [inv_mul_cancel_right,K.trivial s φ (K.difference hg hh)] at ht

end Current

end Lifts

end Layer

end GI.Auxiliary.Radical
