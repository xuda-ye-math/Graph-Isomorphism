import GIReduce.Bound.Ordinary.TopPrincipal.Orbit.Reduced

/-!
# Testable consequences of the surviving branch

Every family of quotient maps detecting projective motion must have
large total log order. This includes families of automorphism groups.
The empty slot case and all bounded permutation projections are
discharged before invoking a geometric model.
-/

namespace GI.Faithful.Ordinary.TopPrincipal.Projected

open GI.Bound GI.Vector.Affine.Frame.Projected

variable {p d a l : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {j : Internal d} {v : Monomial}
    {C : N.Chain a (d+2)}

theorem below_cap (j : Internal d) (v : Monomial) (a l : ℕ) :
    v.eval (Scales.mk d).F j.measure ≤ cap j v a l :=
  (Nat.le_add_right _ _).trans (Monomial.plus_eval _ _ (Scales.mk d).F_pos
    ((by decide : 2 ≤ 16).trans j.min_measure))

theorem binary_cap (j : Internal d) (v : Monomial) (a l : ℕ) :
    2^(v.param*d + v.size*Nat.log 2 j.measure) ≤ cap j v a l := by
  apply le_trans _ (below_cap j v a l)
  rw [pow_add,mul_comm v.param,mul_comm v.size,pow_mul,pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Scales.mk d).W_le_F _)
    (Nat.pow_le_pow_left (Nat.pow_log_le_self _ ((by decide : 0 < 16).trans_le j.min_measure).ne') _)

variable (h : Long j v l C)

include h

theorem Long.nonempty : 0 < C.packed.slots := by
  by_contra! hz
  have he := empty_bound C (Nat.eq_zero_of_le_zero hz)
  exact h.image.not_ge (he.trans ((Nat.two_pow_pos _).trans_le (binary_cap j v a l)))

theorem Long.projection : cap j v a l < Nat.card C.packed.map.range :=
  h.image.trans_le (packed_bound C)

theorem Long.permutation : cap j v a l < C.packed.size.factorial :=
  h.image.trans_le (size_bound C)

theorem Long.weight {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, Group (G i)] [∀ i, Finite (G i)] (f : ∀ i, C.last.child.G →* G i)
    (hf : ∀ g, (∀ i, f i g = 1) → g ∈ C.last.child.Scalars) :
    v.param*d + v.size*Nat.log 2 j.measure < ∑ i, Nat.clog 2 (Nat.card (G i)) := by
  have hk : (MonoidHom.pi f).ker ≤ C.last.child.Scalars :=
    fun g hg => hf g (fun i => congrFun (MonoidHom.mem_ker.mp hg) i)
  have he := (detects (MonoidHom.pi f) hk).trans
    (MonoidHom.pi f).range.card_le_card_group
  rw [Nat.card_pi] at he
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  refine ((binary_cap j v a l).trans_lt h.image).trans_le (he.trans ?_)
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun i _ => Nat.le_pow_clog (by decide) _

end GI.Faithful.Ordinary.TopPrincipal.Projected
