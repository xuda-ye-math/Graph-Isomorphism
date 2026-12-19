import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import Isomorphism.First.Quartic.Ordinary.RowLast.Installed

/-!
# Boundary of the complete ordinary row initialization

The two programs and both fee exponents are chosen before the degree.
There is one table implementation for all three shapes.
-/

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

namespace GI.Verification.QuarticOrdinaryRowLastAudit

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

open GI.RAM GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular GI.Quartic.Large.Linear
open GI.Quartic.Model.Reduced.Installed

theorem all_starts (main : GI.CFSG.Factors)
    (compute : GI.Quartic.TableRAM.EnumerationComputes
      (fun _ hd => Matching.tables base.rates hd main.aut)) :
    ∃ first last : Routine, ∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (N : ℕ),
      a.credit ≤ N → ∀ y, a.visited y →
        Comparison.Starts (a.site y) first last GI.Enumeration.Table.reserve ((layerRoutine main).fee N) N :=
  initializers main compute

#print axioms all_starts
#print axioms GI.Quartic.Model.Reduced.Installed.late_ready

end GI.Verification.QuarticOrdinaryRowLastAudit
