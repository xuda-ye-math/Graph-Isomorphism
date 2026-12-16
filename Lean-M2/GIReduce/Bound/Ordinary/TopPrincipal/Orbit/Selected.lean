import GIReduce.Bound.Ordinary.TopPrincipal.Orbit.Weight
import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Cost

/-!
# The order of the actual selected family

The sum of the binary widths of the selected automorphism groups,
the factorial charge for their permutations and the abelian charges
are compared with the search cap. This argument uses the selection
trace of the actual packing.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Selection

variable {p d a R : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {B : N.Packing N.initial a R} (s : Selection B)

def bits :=
  Nat.clog 2 (abelianCap N.dimension) * s.abelian +
    Nat.clog 2 (Fintype.card s.family.I).factorial + ∑ i, s.family.width i

theorem card_le_bits : N.Scalars.index ≤ 2 ^ s.bits := by
  have hk : B.map.ker ≤ N.Scalars := fun _ h => B.kernel ⟨Subgroup.mem_top _,h⟩
  refine (Subgroup.index_antitone hk).trans (s.fee.trans ?_)
  rw [bits,pow_add,pow_add,pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _) (Nat.le_pow_clog (by decide) _))

end GI.Vector.Affine.Frame.Selection

namespace GI.Faithful.Ordinary.TopPrincipal.Projected

open GI.Bound GI.Vector.Affine.Frame

variable {p d a l b c : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {j : Internal d}
    {C : N.Chain a (d+2)}

theorem Long.selected (h : Long j ⟨b,2*c⟩ l C) (hm : C.last.child.dimension ≤ j.measure^2)
    (s : Selection C.packed) :
    b*d + c*Nat.log 2 C.last.child.dimension < s.bits := by
  have hb : 2^(b*d + c*Nat.log 2 C.last.child.dimension) ≤
      (Monomial.mk b (2*c)).eval (Scales.mk d).F j.measure := by
    rw [pow_add,mul_comm b,mul_comm c,pow_mul,pow_mul,Monomial.eval,pow_mul j.measure]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (Scales.mk d).W_le_F _)
      (Nat.pow_le_pow_left ((Nat.pow_log_le_self _ C.last.positive.ne').trans hm) _)
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (((hb.trans (below_cap j _ a l)).trans_lt h.image).trans_le s.card_le_bits)

end GI.Faithful.Ordinary.TopPrincipal.Projected
