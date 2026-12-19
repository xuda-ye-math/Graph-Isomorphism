import GITheory.FPT.Classification
import Isomorphism.Quartic.Model.Reduced.Realization
import Isomorphism.Enumeration.Consequences

/-!
# Audit the concrete graph machine upstream of the control proof

Only the visible ordinary implementation is supplied to this
intermediate theorem. Both affine routines and the solvable solver
are the particular programs compiled in their own modules.
-/

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

namespace GI.Verification.QuarticReducedInstalledAudit

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

open GI.Quartic GI.RAM.First.Quartic.Inflation
open GI.Quartic.Model.Reduced.Installed

variable (main : GI.CFSG.Factors)
    (B : OrdinaryRAM.Components) (ok : Ready main Solvable.solver B)

theorem no_tariff_input :
    let p := realized main B ok
    ∃ C a b : ℕ, 0 < C ∧
      ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (r t : Rows n), Presents r G → Presents t H →
      ∃ ans, Correct G H ans ∧
        RAM.RunsIn p (encodeInput r t) ((Codec.answer n).put ans)
          (C * 2 ^ (a * (actualDegree r t * Nat.clog 2 (actualDegree r t + 2))) * (n + 2)^b) := by
  obtain ⟨C,a,b,hC,run⟩ := realized_witness main B ok
  exact ⟨C,a,b,hC,(GI.Enumeration.iff_actual_rows _ _ _ _).mp run⟩

include ok in
theorem fpt :
    ∃ (p : RAM.Program) (f : ℕ → ℕ) (c : ℕ), Computable f ∧ (∀ d, 0 < f d) ∧
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        Answers p G H input (f d * (n + 2) ^ c) :=
  (enumeration_of_components main B ok).fpt

#print axioms GI.Quartic.Model.Reduced.Installed.realized_witness
#print axioms no_tariff_input
#print axioms fpt

end GI.Verification.QuarticReducedInstalledAudit
