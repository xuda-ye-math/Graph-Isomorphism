import GITheory.FPT.Classification
import Isomorphism.Quartic.Model.Reduced.Realization

/-!
# Audit the concrete graph machine upstream of the control proof

Only the visible ordinary implementation is supplied to this
intermediate theorem. Both affine routines and the solvable solver
are the particular programs compiled in their own modules.
-/

namespace GI.Verification.QuarticReducedInstalledAudit

open GI.Quartic GI.RAM.First.Quartic.Inflation
open GI.Quartic.Model.Reduced.Installed

variable (main : GI.CFSG.Factors)
    (B : OrdinaryRAM.Components) (ok : Ready main Solvable.solver B)

theorem no_tariff_input :
    let p := realized main B ok
    ∃ C x y : ℕ, 0 < C ∧
      ∀ (n : ℕ) (G H : SimpleGraph (Fin n)) (r t : Rows n), Presents r G → Presents t H →
      ∃ ans steps out, Correct G H ans ∧
        RAM.Halts ⟨[p], RAM.State.initial (encodeInput r t)⟩ steps out ∧
        out.reg 1 = (Codec.answer n).put ans ∧
        ∀ d, DegreeBound G d → DegreeBound H d →
          let cost := (encodeInput r t).length + steps + (out.reg 1).length
          cost ≤ C * 2 ^ (x * d ^ 4) * (n + 2) ^ y ∧
          ∀ q : ℕ, d ^ 4 ≤ q * (1 + Nat.log 2 (n + 2)) →
            cost ≤ C * (n + 2) ^ (2 * (x * q) + y) :=
  (realized_window main B ok).execution

include ok in
theorem fpt :
    ∃ (p : RAM.Program) (f : ℕ → ℕ) (c : ℕ), Computable f ∧ (∀ d, 0 < f d) ∧
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        Answers p G H input (f d * (n + 2) ^ c) :=
  fpt_of_components main B ok

#print axioms GI.Quartic.Model.Reduced.Installed.realized_window
#print axioms no_tariff_input
#print axioms fpt

end GI.Verification.QuarticReducedInstalledAudit
