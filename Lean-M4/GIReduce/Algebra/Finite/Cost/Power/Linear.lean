import GIReduce.Algebra.Finite.Cost.Power.Effective

/-!
# A fixed power before and after prime-field expansion
-/

namespace GI.FiniteAlgebra.Transport.LinearQuestion

open Module Dispatch

variable {F H V P : Type*} [Field F] [Finite F] [Group H] [AddCommGroup V] [Module F V]
    [Fintype P] [DecidableEq H] [DecidableEq P] (q : LinearQuestion F H V P)
    {p e : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (b : Basis (Fin e) (ZMod p) F)
    {A : ℕ} (ha : 16 ≤ A) (hp : p ≤ A) (hd : Fintype.card P ≤ A)
    (hl : q.points.length ≤ A) (hg : q.generators.length ≤ A)

include ha hp hd hl hg

set_option exponentiation.threshold 2048

theorem combinedUnits_power (hn : e*q.dimension ≤ A)
    (hr : q.source.length*e ≤ A) (ht : q.target.length*e ≤ A) :
    q.combinedUnits b ≤ A^970 :=
  (q.combinedUnits_bound b).trans
    (Cost.combinedBound_power ha hp hd hn hn hl hg hr ht)

theorem combinedUnits_power_raw (he : e ≤ A) (hn : q.dimension ≤ A)
    (hr : q.source.length ≤ A) (ht : q.target.length ≤ A) :
    q.combinedUnits b ≤ A^1940 := by
  have ha' : A ≤ A * A := Nat.le_mul_of_pos_right _ ((by decide : 0 < 16).trans_le ha)
  have hu := q.combinedUnits_power b (ha.trans ha') (hp.trans ha') (hd.trans ha')
    (hl.trans ha') (hg.trans ha') (Nat.mul_le_mul he hn)
    (Nat.mul_le_mul hr he) (Nat.mul_le_mul ht he)
  rw [← pow_two,← pow_mul] at hu
  exact hu

end GI.FiniteAlgebra.Transport.LinearQuestion
