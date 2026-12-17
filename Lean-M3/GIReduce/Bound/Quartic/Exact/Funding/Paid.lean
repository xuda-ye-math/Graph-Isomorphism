import GITheory.FPT.Classification
import GIReduce.Bound.Quartic.Exact.Funding.Prepay
import GIReduce.Bound.Quartic.Exact.Core

/-!
# Pricing the two linear exits followed by a prepaid residual

Both linear exits are unchanged. The single extra charge belongs to
the failed-test continuation and leaves the original request tariff
available to each pass.
-/

namespace GI.Quartic.Exact.Funding

open GI.Faithful GI.Faithful.Ordinary

variable {d : ℕ} {hd : 5 ≤ d} {p : Rules} (A : Ordinary.Exact.Residual p d hd) (e : ℕ)

theorem paid_correct (ha : A.Correct) : ((prefund A).lower e).Correct :=
  Ordinary.Exact.Residual.lower_correct _ _ (prefund_correct A ha)

theorem paid_priced (ha : Public A) : Priced ((prefund A).lower e) :=
  lower_priced _ _ (prefund_priced A ha)

theorem paid_scope (p : Rules) (e : ℕ) :
    let s := (prepaid p).withLinear e
    let t := p.withLinear e
    s.prices.bits = t.prices.bits ∧ s.prices.calls = t.prices.calls ∧
      s.ambient = t.ambient ∧ s.base = t.base ∧ s.index = t.index :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem paid_charged (p : Rules) (linear operation direct : ℕ) :
    let r := (prepaid p).withLinear linear
    let q := parameters r operation (layers r.index operation)
    ∃ a l : ℕ, ∀ (main : GI.CFSG.Factors) (d : ℕ) (hd : 5 ≤ d)
      (pick : Choose d) (A : Ordinary.Exact.Residual p d hd), A.Correct → Public A →
      ∀ x : Faithful.Input d,
        let result := (assembled hd pick ((prefund A).lower linear) main operation).solve hd direct x
        x.Good result.answer ∧ (result.answer = none ↔ ¬ ∃ g, g ∈ x.quotientTarget) ∧
        result.tree.degree = x.degree ∧
        result.tree.Branches (requestScale d) q.price.calls.param q.price.calls.size ∧
        result.tree.cost ≤ QuarticBudget 1 a l x.degree d := by
  obtain ⟨a,l,h⟩ := from_solver ((prepaid p).withLinear linear) operation direct
  refine ⟨a,l,?_⟩
  intro main d hd pick A ha hp x
  exact h d hd pick _ main (paid_correct A linear ha) (paid_priced A linear hp) x

end GI.Quartic.Exact.Funding
