import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Price
import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.Charge

/-!
# Table charges for an arbitrary bounded homogeneous frame

The parameter bound applies to internal work only. The packet size
depends polynomially on the frame measure, with no degree factor.
Only the compatible table itself remains as a request.
-/

namespace GI.Vector.Affine.Frame.Coordinate.LocalTable

open GI.Bound GI.Bound.CurrentTop GI.Quartic GI.Tables
open GI.Faithful.Ordinary.TopPrincipal.Fourth (fee structureCharge)

variable {d p n ℓ k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (T : LocalTable N ℓ k) (hz : N.Bounds n)

include hz

theorem weight : N.action.weight ≤ n ^ 6 :=
  N.action.weight_le.trans (N.dimension_eq.ge.trans hz.dimension)

theorem count : T.engine.calls ≤ n ^ 48 :=
  T.calls.trans ((Nat.pow_le_pow_left (weight hz) 8).trans_eq (pow_mul n 6 8).symm)

theorem allowance : T.plan.chart.allowance ≤ n ^ 105 := by
  have h₂ := (by decide : 2 ≤ 16).trans hz.large
  have h₁ := Size.one ((by decide : 1 ≤ 2).trans h₂)
  have nc := T.rows.trans ((Nat.pow_le_pow_left (weight hz) 4).trans_eq
    (pow_mul _ 6 4).symm)
  have nw := Size.mul nc (Size.plus h₂ h₁ (Size.mul (Size.one h₂) hz.gens))
  have nt := Size.mul (Size.one h₂) (Size.mul nc (Size.plus h₂ nw (Size.mul nw nw)))
  have ns := Size.mul nw (Size.plus h₂ nc h₁)
  have nl := Size.plus h₂ (Size.mul hz.degree hz.degree) h₁
  rw [← sq] at nl
  exact Size.plus h₂ (Size.plus h₂ (Size.plus h₂ nt nc) ns) nl

theorem structure_bound : structureCharge T.engine ≤ n ^ 211 := by
  have h₂ := (by decide : 2 ≤ 16).trans hz.large
  have h₁ := Size.one ((by decide : 1 ≤ 2).trans h₂)
  have nl := Size.plus h₂ (Size.mul hz.degree hz.degree) h₁
  have nw := Size.plus h₂ (Size.mul hz.width hz.width) h₁
  rw [← sq] at nl nw
  have na := Size.mul (T.count hz) (Size.plus h₂ nl hz.gens)
  have nb := Size.mul nl (Size.mul (Size.one h₂) nw)
  have nc := (Nat.pow_le_pow_left (Size.plus h₂ hz.dimension h₁) 30).trans_eq
    (pow_mul _ _ 30).symm
  exact Size.plus h₂ (Size.plus h₂ na nb) nc

theorem packet [DecidableEq P] (hg : GammaHat d N.G) (x : N.VectorPair) :
    (T.engine.input x).measure (N.available hg) ≤ ((n^4)^12)^14 := by
  have he := Nat.le_self_pow (by decide : 4 ≠ 0) n
  have hb : N.Bounds (n^4) :=
    ⟨hz.large.trans he,hz.characteristic,hz.degree.trans (Nat.pow_le_pow_left he _),
      hz.width.trans (Nat.pow_le_pow_left he _),hz.points.trans (Nat.pow_le_pow_left he _),
      hz.gens.trans (Nat.pow_le_pow_left he _)⟩
  have ht : N.SmallTable (n^4) (T.engine.input x) := by
    refine ⟨T.rows.trans ?_,T.engine.short x⟩
    rw [← pow_mul,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (weight hz) _
  exact ht.measure hb hg

def tablePrice : Monomial :=
  let cell := (localPrice.substitute ⟨0,3⟩).plus ⟨0,105⟩
  ((Monomial.mk 0 49).product cell).plus ⟨0,211⟩

variable (A : LocalTable N (20282 * eta d) N.dimension)

theorem fee_le (hd : 5 ≤ d) (hm : 0 < N.action.weight) (x : N.VectorPair) :
    fee A.engine x ≤ tablePrice.eval (workScale d) n := by
  have h₂ := (by decide : 2 ≤ 16).trans hz.large
  have hw := localBudget_le hd hm (h₂.trans (Nat.le_self_pow (by decide : 3 ≠ 0) n))
    ((weight hz).trans_eq (pow_mul _ 3 2)) (hz.dimension.trans_eq (pow_mul _ 3 2))
  have hc : localBudget N.action.weight (20282 * eta d) N.dimension +
      A.plan.chart.allowance ≤
      ((localPrice.substitute ⟨0,3⟩).plus ⟨0,105⟩).eval (workScale d) n := by
    apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) h₂)
    rw [Monomial.substitute_eval]
    simp only [Monomial.eval,pow_zero,one_mul]
    exact Nat.add_le_add hw (A.allowance hz)
  have h := Nat.add_le_add A.engine.limit (A.engine.entryWork_bound x)
  rw [Nat.add_comm _ (A.engine.calls * _),← Nat.succ_mul] at h
  apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) h₂)
  rw [Monomial.product_eval]
  simp only [Monomial.eval,pow_zero,one_mul]
  apply Nat.add_le_add _ (A.structure_bound hz)
  exact h.trans (Nat.mul_le_mul
    (Size.plus h₂ (A.count hz) (Size.one ((by decide : 1 ≤ 2).trans h₂))) hc)

end GI.Vector.Affine.Frame.Coordinate.LocalTable
