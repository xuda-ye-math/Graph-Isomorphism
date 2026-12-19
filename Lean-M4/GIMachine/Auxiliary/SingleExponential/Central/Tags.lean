import GIMachine.Auxiliary.SingleExponential.Central.Input
import GIMachine.Auxiliary.SingleExponential.Central.Axes

/-!
# Sifting the two reciprocal matrix lifts together

A tag stores the chosen matrix of a projective label and the matching
matrix of the small realization. The pivot removed from the former is
multiplied into the latter. Both are thus determined by the label.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open Elimination Module ExtensionRows

open Matrix.GeneralLinearGroup First.Labels Central

namespace Input

variable (q : Input)

abbrev factor (x : q.E) := multiplier q.x.basis q.first (q.matrix x)

theorem canon_matrix (x : q.E) :
    canon q.x.basis q.first (q.matrix x) = q.matrix (q.sectionAt (q.D.p x)) :=
  canonical _ _ _ q.ρ q.one _ x.property

variable {I : Type} [Fintype I] [DecidableEq I]

theorem change_pair (x : q.E) (M : GL I q.K.F) :
    q.D.pair (q.sectionAt (q.D.p x)) (scalar I (q.factor x) * M) = q.D.pair x M := by
  let y := q.sectionAt (q.D.p x)
  let z : q.D.p.ker :=
    ⟨y*x⁻¹,MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,q.label_section,mul_inv_cancel])⟩
  have hz : z.val * x = y := inv_mul_cancel_right _ _
  have hc : q.D.χ z = q.factor x := by
    have he : Matrices.coefficient q.ρ q.one z = (q.factor x)⁻¹ := by
      apply Matrices.detect
      intro v
      change push v (q.matrix (y*x⁻¹)) = _
      rw [map_mul,map_inv,push_mul]
      apply (asEquiv (q.matrix x)).injective
      change push (push _ _) _ = _
      rw [inv_push,map_smul,show q.matrix y = _ from (q.canon_matrix x).symm,apply_canon]
      rfl
    change (Matrices.coefficient q.ρ q.one z)⁻¹ = _
    rw [he,inv_inv]
  change q.D.pair y _ = _
  rw [← hz,← hc,← q.D.pair_mul,q.D.diagonal_one,one_mul]

end Input

structure Table where
  q : Input
  v : Atom.View
  f : v.G →* q.v.G
  r : Realization q.D f
  a : Axes r.I

namespace Table

variable (t : Table)

abbrev point (g : t.v.G) := t.q.sectionAt (t.f g)

abbrev small (g : t.v.G) := t.r.value g (t.point g) (t.q.label_section (t.f g))

theorem pair_small (g : t.v.G) :
    t.q.D.pair (t.point g) (t.small g) = t.r.lift g := t.r.pair_value _ _ _

theorem label (g : t.v.G) (x : t.q.E) (M : GL t.r.I t.q.K.F)
    (hx : t.q.D.pair x M = t.r.lift g) : t.q.D.p x = t.f g := by
  rw [← t.q.D.down_pair x M,hx,t.r.project]

theorem normalize (g : t.v.G) (x : t.q.E) (M : GL t.r.I t.q.K.F)
    (hx : t.q.D.pair x M = t.r.lift g) :
    scalar _ (t.q.factor x) * M = t.small g := by
  have he := t.label g x M hx
  apply t.q.D.injective (t.point g)
  rw [t.pair_small,point,← he,t.q.change_pair,hx]

theorem point_eq (g : t.v.G) (x : t.q.E) (M : GL t.r.I t.q.K.F)
    (hx : t.q.D.pair x M = t.r.lift g) :
    canon t.q.x.basis t.q.first (t.q.matrix x) = t.q.matrix (t.point g) := by
  rw [t.q.canon_matrix,t.label g x M hx]

theorem small_one : t.small 1 = 1 := by
  apply t.q.D.injective (t.point 1)
  rw [pair_small,map_one,point,map_one,t.q.section_one,t.q.D.pair_one]

abbrev entry (g : t.v.G) := t.a.encode t.q.K (t.small g)

abbrev tag (g : t.v.G) := pair (t.q.x.op (t.q.matrix (t.point g))) (t.entry g)

abbrev smallSpace := (t.a.vectors t.q.K).liftSpace t.a.positive

abbrev model : Evaluate.Model where
  v := t.v
  tag := t.tag
  cap := 2 * (t.q.x.liftSpace t.q.positive).opCap + 1 + t.smallSpace.opCap
  bound g := by
    rw [tag,pair_length]
    exact Nat.add_le_add (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ ((t.q.x.liftSpace t.q.positive).op_length _)) _)
      (t.smallSpace.op_length _)

end Table

end GI.RAM.Auxiliary.SingleExponential.Lifts
