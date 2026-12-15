import GIReduce.Bound.Ordinary.TopPrincipal.Orbit.Adapter
import GIReduce.Bound.Ordinary.TopPrincipal.Orbit.Cost

/-!
# Remaining obligations after two bounded tests

The surviving child has a large scalar quotient and a large
restricted dimension. Its retained letter packet has too many
letters or too large a subgroup index. Both tests run before
the geometric construction is called.
-/

noncomputable section

namespace GI.Faithful.Ordinary.TopPrincipal.Projected

open GI.Bound GI.Vector.Affine.Frame.Coordinate
open GI.Vector.Affine.Frame.Projected

variable {p d a l : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {j : Internal d}

def cap (j : Internal d) (v : Monomial) (a l : ℕ) :=
  (threshold v a l).eval (Scales.mk d).F j.measure

structure Long (j : Internal d) (v : Monomial) (l : ℕ) (C : N.Chain a (d+2)) : Prop where
  image : cap j v a l < C.last.child.Scalars.index
  packet : ¬ Ready C.packed.packet.cover (cap j v a l) l
  dimension : (d+2)^l < C.last.child.dimension

variable (C : N.Chain a (d+2)) (v : Monomial) (l : ℕ) (hd : 5 ≤ d)

include hd in
theorem dim_large (j : Internal d)
    (hp : ¬ Ready C.packed.packet.cover (cap j v a l) l) :
    (d+2)^l < C.last.child.dimension := by
  by_contra! hm
  obtain ⟨hi,hc⟩ := short_slot C ((by decide : 2 ≤ 5).trans hd) hm
  exact hp ⟨hi.trans (threshold_le v j),hc⟩

def priceBoth (a l : ℕ) (u v : Monomial) :=
  let w := threshold v a l
  (price w).plus ((slotPrice w l).plus u)

def both (hz : C.last.child.Bounds (j.single hd).measure)
    (hm : C.last.child.dimension ≤ j.measure^2) (u : Monomial)
    (fallback : Long j v l C → Engine C.last.child (u.eval (Scales.mk d).F j.measure)) :
    Engine C.last.child ((priceBoth a l u v).eval (Scales.mk d).F j.measure) := by
  let E := GI.Vector.Affine.Frame.Projected.select C.last.simple C.last.positive
    (cap j v a l) fun he =>
      viaPacket C.packed.packet.cover C.last.simple C.last.positive (cap j v a l) l
        fun hp => fallback ⟨he,hp,dim_large C v l hd j hp⟩
  refine GI.Vector.Affine.Frame.Projected.extend E 0 ?_
  have h₁ := (Scales.mk d).F_pos
  have h₂ := (by decide : 2 ≤ 16).trans j.min_measure
  rw [zero_add]
  apply le_trans _ (Monomial.plus_eval _ _ h₁ h₂)
  apply Nat.add_le_add (price_le hz hm (threshold v a l))
  exact (Nat.add_le_add_right (slot_le hd hm (threshold v a l) l) _).trans
    (Monomial.plus_eval _ _ h₁ h₂)

end GI.Faithful.Ordinary.TopPrincipal.Projected
