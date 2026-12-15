import GIReduce.Abelian.Types.Ordinary.Active

/-!
# Principal mixed entry and original cover restoration

The stamped dialogue carries its own denominator and reaches the
projected top only on the checked branch. The active fragments use
the actual recursive addresses of both the linear and perfect
cases. This audit does not supply handlers for those addresses.
-/

namespace GI.Verification.PrincipalTypesAudit

open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Elementary
open GI.Faithful.Layer GI.FiniteAlgebra.Transport
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U]
    (q : Task B U k) (F : Ordinary.Frame j)
    (hu : U.group ≤ F.kernel) (ha : ¬ q.topOnly F) (he : F.Exact)
    (x : q.leaf.frame.V) (g : q.MarkedService F hu ha)

theorem actual_trace (w : ℕ) :
    let p := q.runStamped F hu ha he x
    p.localCost g = 0 ∧
    ((p.requests g).map (q.markPrice F hu ha w)).sum ≤ w ∧
    ((p.requests g).map (fun i => (q.markMass F hu ha i : ℝ)^4)).sum ≤
      ((0 : ℕ) : ℝ)^4 + 32 * (Nat.clog 2 (Nat.card q.leaf.frame.V) : ℝ)^4 :=
  ⟨q.stamped_local F hu ha he x g,q.stamped_price F hu ha he x g w,
    q.stamped_fourth F hu ha he x g⟩

theorem actual_denominator (h : q.LinearBefore F hu ha he x (q.readMarked F hu ha g))
    (y : q.PrincipalRequest F hu ha)
    (hy : .preliminary y ∈ (q.runLinear F hu ha he x).requests (q.readMarked F hu ha g)) :
    q.LinearReady F hu ha y ∧
    (q.principalDirect F hu ha he (q.saved F hu ha g)).Valid (q.principalInterpret F hu ha)
      ((q.orbitProjection F).top q.leaf.frame.action)
      ((q.orbitProjection F).kernelProduct q.leaf.frame.action) :=
  ⟨q.linear_ready F hu ha he x _ h y hy,
    q.principal_direct_valid F hu ha he _ (q.saved_valid F hu ha he x g h y hy)⟩

#print axioms actual_trace
#print axioms actual_denominator
#print axioms Task.principal_direct_lengths
#print axioms Task.stamped_guards
#print axioms Task.stamped_correct
#print axioms Task.principalFee_bound
#print axioms Task.linearController
#print axioms Task.raisedController
#print axioms Task.principal_charges
#print axioms Frame.Equation.linearFragment
#print axioms Frame.Equation.raisedContinuation
#print axioms Frame.Equation.linear_edges
#print axioms Frame.Equation.linear_copy_edges
#print axioms LinearSolver.trackedPorts
#print axioms LinearSolver.active
#print axioms LinearSolver.activeCopy

end GI.Verification.PrincipalTypesAudit
