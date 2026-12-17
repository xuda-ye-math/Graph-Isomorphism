import GIReduce.Vector.Execution.Effective
import GIReduce.Position.Budget.Effective

/-!
# Audit the weighted vector conclusion

Spell out membership, generator compression and the numerical
weight without using the definitions of the solution set, the
shortness predicate or the weighted measure in the statement.
-/

noncomputable section

namespace GI.Verification.VectorAudit

open GI.Position GI.Position.Batches GI.Position.Batches.Mixed
open GI.Position.Batches.Mixed.Vector GI.FiniteAlgebra.Transport Module MulOpposite

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {t : ℕ} [Group G] [DecidableEq ι]
  [Field F]


variable [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F] [Finite G]

variable (N : Node.{u} G ι P F t) (s : Scales)
    (hd : 5 ≤ s.d) (hg : Gamma s.d N.initialGroup) (hD : N.degree ≤ s.d^10)
    (hp : N.degree ≤ 2^t) (ht : 0 < t) (ht' : t ≤ 100000*s.r^2)
    (aux : Auxiliary.Solver.{u,w} F)
variable {c k : ℕ} [Fact c.Prime] [Algebra (ZMod c) F] (e : Basis (Fin k) (ZMod c) F)
variable [Finite F] (ops : Operations.{u} P F)



def weight := ∑ x : N.X, (Nat.log 2 (max 1
  (Nat.clog 2 (Nat.card (N.A.locals (N.A.color x))))) + 1)

include hd hg hD hp ht ht' in
theorem complete :
    let z := initial N s hd hg hD hp ht ht'
    let out := (z.execute e aux ops).answer
    (∀ g : N.L, g ∈ answers out ↔ ∃ u : N.Cˣ,
      op u.val • N.D.action.act (N.η g) N.x = N.y) ∧
    (∀ r, out = some r → r.generators.length ≤ (Fintype.card P)^2) ∧
    z.executedVisits e aux ops ≤ 2^(State.factor*(weight N+s.d)) ∧
    z.executedRequests e aux ops ≤ 2^(State.totalFactor*(weight N+s.d)) := by
  intro z out
  obtain ⟨he,hs,hv,hw⟩ := generated_transport N s hd hg hD hp ht ht' aux e ops
  refine ⟨?_,?_,hv,hw⟩
  · intro g
    unfold out z
    rw [he]
    rfl
  · intro r hr
    let D := N.R.domain.restrict N.η N.R.injective
    have h := (hs r hr).trans (card_le_degree_pow D.action D.injective)
    rw [Nat.card_eq_fintype_card] at h
    rw [pow_two]
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

/- A direct solver with no auxiliary oracle and no linear oracle.
The counts do not include the internal orbit search for linear transport. -/
include hd hg hD hp ht ht' in
theorem direct :
    let z := initial N s hd hg hD hp ht ht'
    let out := (z.direct e).answer
    (∀ g : N.L, g ∈ answers out ↔ ∃ u : N.Cˣ,
      op u.val • N.D.action.act (N.η g) N.x = N.y) ∧
    z.scanTests e (Operations.mathematical P F) ≤
      2^(State.totalFactor*(weight N+s.d)+(24*2^23)*(s.d*s.r)) := by
  intro z out
  obtain ⟨he,_,_,hw⟩ := direct_transport N s hd hg hD hp ht ht' e
  refine ⟨?_,hw⟩
  intro g
  unfold out z
  rw [he]
  rfl

include hd hg hD hp ht ht' in
theorem computed :
    let z := initial N s hd hg hD hp ht ht'
    let policy : Operations.{u} P F := Operations.ofFieldBasis P e
    let out := (z.execute e (Auxiliary.scanSolver e) policy).answer
    (∀ g : N.L, g ∈ answers out ↔ ∃ u : N.Cˣ,
      op u.val • N.D.action.act (N.η g) N.x = N.y) ∧
    (∀ r, out = some r → r.generators.length ≤ (Fintype.card P)^2) ∧
    z.executedRequests e (Auxiliary.scanSolver e) policy ≤ 2^(State.totalFactor*(weight N+s.d)) ∧
    z.scanTests e policy ≤
      2^(State.totalFactor*(weight N+s.d)+(24*2^23)*(s.d*s.r)) := by
  intro z policy out
  have h := complete N s hd hg hD hp ht ht' (Auxiliary.scanSolver e) e policy
  exact ⟨h.1,h.2.1,h.2.2.2,(scanned_transport N s hd hg hD hp ht ht' e).2.2.2⟩

#print axioms computed
#print axioms GI.Position.Batches.Mixed.effective_letter_transport
#print axioms GI.Position.Batches.Mixed.effective_local_transport
#print axioms GI.Position.Batches.Ordinary.Letters.Input.effective_transport
#print axioms complete
#print axioms direct
#print axioms State.span_charge
#print axioms GI.Auxiliary.Input.successes_eq
#print axioms GI.Selection.Family.charge
#print axioms GI.Selection.letter_price
#print axioms State.execute_eq
#print axioms State.calls_eq
#print axioms State.expense_eq
#print axioms Context.Corrections.jobBasis_standard
#print axioms Context.Corrections.jobRows_length
#print axioms GI.FiniteAlgebra.Products.workspace

end GI.Verification.VectorAudit
