import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Live

/-!
# Testing the auxiliary vector gate at uniform program order

The active handler is still an explicit argument. This check only
discharges zero comparisons and ensures the dispatch and its cost do
not introduce degree-dependent choices of code or exponent.
-/

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

namespace GI.Verification.QuarticAuxiliaryGateAudit

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

open GI.RAM GI.Quartic.OrdinaryRAM GI.Quartic.Large.Linear.Jobs
open GI.Faithful.Ordinary.Frame

theorem uniform (t : Raised.Plan) (e m : ℕ) (code : Kind → Block) (C r : ℕ)
    (run : ∀ {d k : ℕ} {hd : 5 ≤ d} {U : Installation t e hd k}
      (a : Invocation U) (n : ℕ), a.credit ≤ n → Visible.ActiveCases a m code (C * n^r)) :
    ∃ (extra : Kind → Block) (A b : ℕ), ∀ {d k : ℕ} {hd : 5 ≤ d}
      {U : Installation t e hd k} (a : Invocation U) (n : ℕ), a.credit ≤ n →
      Visible.Cases a.I a.P a.f m extra a.reached (A * n^b) := by
  obtain ⟨A,b,paid⟩ := Visible.fixed_price t e
  exact ⟨Visible.guarded m code,C + A,max r b,
    fun a n hn => paid a m code C r n hn (run a n hn)⟩

#print axioms Transport.Data.read
#print axioms Transport.Data.columns
#print axioms Transport.Data.trivialReply
#print axioms Transport.dispatch
#print axioms Transport.Gate.zero
#print axioms Transport.Gate.nonzero
#print axioms Transport.Fits.length
#print axioms Visible.terminal
#print axioms Visible.comparison_zero
#print axioms Visible.probe_live
#print axioms Visible.recursive_live
#print axioms Visible.uniform_price
#print axioms Visible.with_gate
#print axioms Visible.fixed_price
#print axioms uniform

end GI.Verification.QuarticAuxiliaryGateAudit
