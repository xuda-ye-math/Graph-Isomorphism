import GIReduce.Bound.Height.Initial.Scale
import GITheory.FPT.Classification
import GIReduce.Bound.Ordinary.Enlarge.Quartic.Model

/-!
# Structural recursion audit

The local reserve pays for three preliminary stages. The registered
execution is independent of the register and the visit bound holds
for all raw replies. The final tests expose both scales and include
the cost of the external requests at their actual lengths.
-/

namespace GI.Verification.QuarticStructureAudit

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Quartic

set_option exponentiation.threshold 1024

variable {d k e : ℕ} {hd : 5 ≤ d} {j : Internal d} {t : Raised.Plan}
    {table q : Rules} (S : Core t hd k) (h : Bounds t e table q)
    (T : ConfinedEquations hd k q) (D : Dispatch S e table)

theorem stages (hd : 5 ≤ d) (p : Mixed.Budget t e) (j : Internal d) :
    3 * t.other.prices.work.eval (2^(d^4)) j.measure ≤
      t.rules.prices.work.eval (2^(d^4)) j.measure ∧
    3 * t.other.prices.calls.eval (Scales.mk d).P j.measure ≤
      t.rules.prices.calls.eval (Scales.mk d).P j.measure := by
  rw [Nat.mul_comm, Nat.mul_comm 3]
  exact ⟨(Nat.le_div_iff_mul_le (by decide : 0 < 3)).mp (stage_work hd p j),
    (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mp (stage_calls p j)⟩

theorem independent (F : Frame j) (P Q : F.Register)
    (hp : ∀ i m, F.lift i m = P.lift i m) (hq : ∀ i m, F.lift i m = Q.lift i m)
    (he : F.Exact) (hh : Matching.Blocked F hd t.rules.aggregate S.order) :
    (registered S h T D).expand j F P hp he hh =
      (registered S h T D).expand j F Q hq he hh := rfl

theorem raw (F : Frame j) (he : F.Exact) (hm : 0 < F.taskMass)
    (f : ∀ z : F.Request t.rules, z.val.Reply) :
    let B := execution S h T (D F he hm) he hm
    B.program.count f B.root ≤ j.measure^(GI.Bound.HeightScale.visitExponent) ∧
      B.run.localCost f ≤ j.measure^(GI.Bound.HeightScale.visitExponent) *
        t.rules.prices.work.eval (2^(d^4)) j.measure ∧
      (B.run.requests f).length ≤ j.measure^(GI.Bound.HeightScale.visitExponent) *
        t.rules.prices.calls.eval (Scales.mk d).P j.measure ∧
      ∀ z ∈ B.run.requests f, z.val.measure ≤
        t.rules.prices.bits.eval (Scales.mk d).P j.measure := by
  let L := D F he hm
  let B := execution S h T L he hm
  have hc := B.count f S.models S.estimates (program_balanced S h T L)
  obtain ⟨hw, hn, hb⟩ := run_price B f S.models S.estimates
    (program_balanced S h T L) (program_priced S h T L)
  refine ⟨hc,?_,?_,hb⟩
  · change _ ≤ (Rules.visitPower.product _).eval _ _ at hw
    rw [Monomial.product_eval, Rules.visitPower, Monomial.eval, pow_zero, one_mul] at hw
    exact hw
  · change _ ≤ (Rules.visitPower.product _).eval _ _ at hn
    rw [Monomial.product_eval, Rules.visitPower, Monomial.eval, pow_zero, one_mul] at hn
    exact hn

variable (base : Raised.Plan) (k : ℕ) (main : GI.CFSG.Factors)
    (hd : 5 ≤ d) (A : Active (Model.plan base k) (Model.width base k) hd k)
    (F : Frame j) (he : F.Exact) (f : ∀ z : F.Request (Model.rules base k), z.val.Reply)

theorem transcript :
    let P := (Model.solver base k main hd A).expand j F he
    let c := Model.rules base k
    ((∀ z ∈ P.requests f, z.val.Good (f z)) → j.Good (P.run f)) ∧
    P.localCost f ≤ c.prices.work.eval (2^(d^4)) j.measure ∧
    (P.requests f).length ≤ c.prices.calls.eval (2^(d^2)) j.measure ∧
    ∀ z ∈ P.requests f, z.val.measure ≤ c.prices.bits.eval (2^(d^2)) j.measure :=
  ⟨Model.solver_correct base k main hd A j F he f,
    Model.solver_priced base k main hd A j F he f⟩

theorem paid (fee : F.Request (Model.rules base k) → ℕ) (unit : Monomial)
    (hf : ∀ z, fee z ≤ unit.eval (2^(d^4)) z.val.measure) :
    let P := (Model.solver base k main hd A).expand j F he
    let p := (Model.rules base k).prices
    P.totalCost f fee ≤
      (p.work.plus (p.calls.asWork.product (unit.substitute p.bits.asWork))).eval
        (2^(d^4)) j.measure :=
  GI.Quartic.total_work ((by decide : 2 ≤ 16).trans j.min_measure)
    (Model.solver_priced base k main hd A j F he f) fee unit (fun z _ => hf z)

#print axioms stages
#print axioms independent
#print axioms raw
#print axioms transcript
#print axioms paid
#print axioms ready_bounds
#print axioms Core.dispatch
#print axioms Core.top
#print axioms registered_correct
#print axioms registered_priced
#print axioms Model.solver_correct
#print axioms Model.solver_priced

end GI.Verification.QuarticStructureAudit
