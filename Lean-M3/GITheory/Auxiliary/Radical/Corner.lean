import GITheory.Auxiliary.Radical.Spatial
import GITheory.Auxiliary.Residue.Necessary

/-!
# The rectangular component of a shifted layer

A central idempotent of the semisimple quotient need not act centrally
on the radical layer. Taking the two different endpoints removes the
shift at every permutation without taking a quotient of the layer.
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


structure Corner where
  f : K.coeff
  idem : IsIdempotentElem f.val
  central : ∀ x : W M, f.val*x = x*f.val

namespace Corner

variable {K} (D : K.Corner)

def e : K.coeff := 1 - D.f

theorem ef : D.e * D.f = 0 := by
  apply Subtype.ext
  change (1-D.f.val)*D.f.val = 0
  rw [sub_mul,one_mul,D.idem.eq,sub_self]

theorem fe : D.f * D.e = 0 := by
  apply Subtype.ext
  change D.f.val*(1-D.f.val) = 0
  rw [mul_sub,mul_one,D.idem.eq,sub_self]

theorem idempotent : IsIdempotentElem D.e.val := by
  change (1-D.f.val)*(1-D.f.val) = 1-D.f.val
  rw [sub_mul,one_mul,mul_sub,mul_one,D.idem.eq,sub_self,sub_zero]

theorem central_e (x : W M) : D.e.val*x = x*D.e.val := by
  change (1-D.f.val)*x = x*(1-D.f.val)
  rw [sub_mul,mul_sub,one_mul,mul_one,D.central]

theorem fixed {c : K.coeff} (hc : ∀ x : W M, c.val*x = x*c.val)
    (hg : K.valid a g) : (K.normal hg).inverse.change c = c := by
  apply Subtype.ext
  change ((L.image g)⁻¹).val*c.val*(L.image g).val = c.val
  rw [mul_assoc,hc,← mul_assoc,Units.inv_mul,one_mul]

def component : End F L.V :=
  ((K.actions s).post D.f).comp ((K.actions s).left D.e)

theorem eval (v : L.V) :
    D.component s v = (K.actions s).post D.f ((K.actions s).left D.e v) := rfl

theorem equivariant (hg : K.valid a g) (v : L.V) :
    L.act g (D.component s v) = D.component s (L.act g v) := by
  rw [D.eval,D.eval,K.act_post s hg,K.act_left s hg,fixed D.central hg,fixed D.central_e hg]

theorem shift_zero [Finite M] {w : L.V} (hw : L.linear w = L.delta) (i : G) :
    D.component s (S.shift w i) = 0 := by
  have hc : (K.actions s).left D.e (S.shift w i) =
      (K.actions s).post D.e (S.shift w i) :=
    S.central w hw s i (K.embed D.e)
  rw [D.eval,hc,← Actions.post_mul,D.ef,Actions.post,op_zero,map_zero]
  rfl

theorem necessary [Finite M] {w : L.V} (hw : L.linear w = L.delta)
    {y : L.V} (hg : K.valid a g) (hh : S.hits w a g y) :
    L.act g (D.component s (-w)) = D.component s y := by
  change L.act g (-w) + S.shift w a = y at hh
  rw [D.equivariant s hg,← hh,map_add,D.shift_zero s hw,add_zero]

theorem endpoints {v : L.V} (hv : D.component s v ≠ 0) :
    D.e ≠ 0 ∧ D.f ≠ 0 := by
  rw [D.eval] at hv
  constructor
  · intro h
    apply hv
    rw [h,map_zero]
    exact map_zero _
  · intro h
    apply hv
    rw [h,Actions.post,op_zero,map_zero]
    rfl

end Corner

end Current

end Lifts

end Layer

end GI.Auxiliary.Radical
