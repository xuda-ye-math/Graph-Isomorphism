import GITheory.FPT.Classification
import GIReduce.Bound.Quartic.Exact.Funding.Paid
import Isomorphism.Quartic.Model.Budgeted.Machine

/-!
# Prepaid hard expansions in the graph machine

The public solver has the same projection index, the same linear
prefix and the same short replies. Only after both exits fail does
the machine receive credit for the extra quartic computation.
-/

noncomputable section

namespace GI.Quartic.Model.Budgeted.Paid

open GI.Bound GI.Faithful.Ordinary
open GI.Quartic.Exact.Funding (Actions Capped fixed prepaid prefund paid_correct paid_priced)
open GI.RAM.QuarticProjection (OrdinaryResidual)

variable (base : Frame.Raised.Plan) (k : ℕ) (find w b : Monomial) (r : Tables.Rates)
    (main : GI.CFSG.Factors) (c : ℕ → Monomial) (A : Actions base k find w r c)
    (capped : Capped b c) (e : ℕ)

abbrev rules :=
  (prepaid (hardRules (fixed base k find w b r) k)).withLinear (operation (fixed base k find w b r) k)

def hard : Large.Linear.Family (prepaid (hardRules (fixed base k find w b r) k)) :=
  fun d hd => prefund (Budgeted.hard base k find w b r main c A d hd)

def solvers : Large.Solvers (rules base k find w b r) :=
  fun d hd => (hard base k find w b r main c A d hd).lower (operation (fixed base k find w b r) k)

theorem correct (d : ℕ) (hd : 5 ≤ d) :
    (solvers base k find w b r main c A d hd).Correct :=
  paid_correct _ _ (Exact.Funding.hard_correct base k find w b r main (c d) hd (A d hd))

include capped in
theorem priced (d : ℕ) (hd : 5 ≤ d) :
    Exact.Priced (solvers base k find w b r main c A d hd) :=
  paid_priced _ _ (Exact.Funding.hard_priced base k find w b r main (c d) hd (A d hd) (capped d hd))

variable {m : ℕ} {t : Tables.Rates} (hm : reserve t ≤ m)
    (Q : Large.Entry.Replay m (solvers base k find w b r main c A))
    (O : OrdinaryResidual (m+1) (ordinaries main (rules base k find w b r) e))

include capped in
theorem machine_window :
    HasWindow (layerProgram m t (Table.prepared 40 m t hm).code Q.code
      (projected main (rules base k find w b r) e O).code) :=
  Budgeted.entry_window (solvers base k find w b r main c A) e main
    (correct base k find w b r main c A) (priced base k find w b r main c A capped)
    ((reserve_min t).trans hm) (Table.prepared 40 m t hm) Q
    (projected main (rules base k find w b r) e O)

include capped hm Q O in
theorem uniform_of_machine : UniformQuarticGI :=
  (machine_window base k find w b r main c A capped e hm Q O).uniform

end GI.Quartic.Model.Budgeted.Paid
