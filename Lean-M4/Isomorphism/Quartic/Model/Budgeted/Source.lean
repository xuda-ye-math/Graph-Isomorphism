import GITheory.FPT.Classification
import GIReduce.Bound.Quartic.Exact.Funding.Services
import Isomorphism.Quartic.Model.Linear

/-!
# Uniform ports for the two physical frame entries

Only the hard branch uses the degree-dependent family. Both early
linear exits use the fixed rules of the exported model. The two
passes can consume the very same transcript processor.
-/

noncomputable section

namespace GI.Quartic.Model.Budgeted

open GI.Bound GI.Faithful.Ordinary
open GI.Quartic.Exact.Funding (fixed Actions Capped)
open GI.Quartic.Large (Entry)
open GI.Quartic.Large.Linear (Probe Positive Residual)

variable (base : Frame.Raised.Plan) (k : ℕ) (find w b : Monomial) (r : Tables.Rates)
    (main : GI.CFSG.Factors) (c : ℕ → Monomial) (A : Actions base k find w r c)

def hard : Large.Linear.Family (hardRules (fixed base k find w b r) k) :=
  fun d hd => Exact.Funding.hard base k find w b r main (c d) hd (A d hd)

def solvers : Large.Solvers (Frame.Quartic.Model.rules (fixed base k find w b r) k) :=
  fun d hd => Exact.Funding.solver base k find w b r main (c d) hd (A d hd)

theorem correct (d : ℕ) (hd : 5 ≤ d) :
    (solvers base k find w b r main c A d hd).Correct :=
  Exact.Funding.solver_correct base k find w b r main (c d) hd (A d hd)

theorem priced (capped : Capped b c) (d : ℕ) (hd : 5 ≤ d) :
    Exact.Priced (solvers base k find w b r main c A d hd) :=
  Exact.Funding.solver_priced base k find w b r main (c d) hd (A d hd) (capped d hd)

theorem lower_eq :
    (fun d hd => (hard base k find w b r main c A d hd).lower
      (operation (fixed base k find w b r) k)) = solvers base k find w b r main c A := rfl

variable {m : ℕ}
    (p : Probe m (hardRules (fixed base k find w b r) k)
      (operation (fixed base k find w b r) k) Entry)
    (a : Positive m (hardRules (fixed base k find w b r) k)
      (operation (fixed base k find w b r) k) Entry)
    (z : Residual m (hard base k find w b r main c A) Entry)

def replay : Entry.Replay m (solvers base k find w b r main c A) :=
  Large.Linear.entryReplay p a z

theorem replay_code :
    (replay base k find w b r main c A p a z).code =
      Large.Linear.dispatch m p.code a.code z.code := rfl

end GI.Quartic.Model.Budgeted
