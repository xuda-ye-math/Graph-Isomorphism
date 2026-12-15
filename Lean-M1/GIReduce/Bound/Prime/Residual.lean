import GIReduce.Bound.Prime.Terminal
import GIReduce.Bound.Layers.Residual

/-!
# Residual projections with no ambient-normal prime quotient

The refined algorithm replaces the earlier search at the same work
price. It calls the external service at most once and supplies all
the original guards as well as the scalar obstruction.
-/

namespace GI.Faithful

open GI.Bound GI.Faithful.Layer

variable {d k e N : ℕ} {a : Monomial}

structure PrimeProjection (d k : ℕ) where
  run (N : ℕ) (t : TopQuestion d) : BeyondPowers k N t → t.J.cyclicLifts = [] →
    (w : Barrier t.J (projectedCap d N)) → w.NoPrime → t.Reply × ℕ

namespace PrimeProjection

variable (A : PrimeProjection d k) (t : TopQuestion d) (h : BeyondPowers k N t)
    (he : t.J.cyclicLifts = [])

def Correct : Prop :=
  ∀ n (x : TopQuestion d) h he w hw, x.Good (A.run n x h he w hw).1

def Priced (p : Monomial) : Prop :=
  ∀ n x h he w hw, (A.run n x h he w hw).2 ≤ p.eval (Scales.mk d).F n

def ask : (t.refinedLast h).Reply × ℕ :=
  match hf : (t.refinedLast h).tryTerminal (N^26) with
  | some r => (r,0)
  | none => A.run (N^26) (t.refinedLast h) (t.refined_failed h he hf)
      (t.refined_empty h) (t.primeBarrier h he hf) (t.primeBarrier_stable h he hf)

theorem ask_good (ha : A.Correct) : (t.refinedLast h).Good (A.ask t h he).1 := by
  unfold ask
  split
  · exact (t.refinedLast h).tryTerminal_good ‹_›
  exact ha _ _ _ _ _ _

theorem ask_price (ha : A.Priced a) :
    (A.ask t h he).2 ≤ (a.substitute ⟨0,26⟩).eval (Scales.mk d).F N := by
  rw [Monomial.substitute_eval,show (Monomial.mk 0 26).eval (Scales.mk d).F N = N ^ 26 by
    simp [Monomial.eval]]
  unfold ask
  split
  · exact Nat.zero_le _
  exact ha _ _ _ _ _ _

variable (ha : A.Correct)

def extend (e : ℕ) : OrdinaryProjection d k where
  run _ x hb hh :=
    let z := A.ask x hb hh
    let hz := (A.ask_good x hb hh ha).1
    (x.finishPairs (x.unwind (x.refined hb.1.1.1.1).data hz).data,
      z.2 + x.refinedFee hb.1.1.1.1 hz e)

theorem correct : (A.extend ha e).Correct := fun _ x hb hh =>
  x.unwind_good (x.refined hb.1.1.1.1).data (A.ask_good x hb hh ha).1

theorem priced (hp : A.Priced a) :
    (A.extend ha e).Priced (LargeProjection.price e a) := by
  intro n x hb hh
  have hn := (by decide : 2 ≤ 16).trans (x.min_measure.trans hb.1.1.1.1)
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos hn)
  exact Nat.add_le_add (A.ask_price x hb hh hp) (x.refined_price hb.1.1.1.1 _)

end PrimeProjection
end GI.Faithful
