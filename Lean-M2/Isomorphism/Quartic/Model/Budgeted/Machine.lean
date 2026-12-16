import GITheory.FPT.Classification
import Isomorphism.Quartic.Model.Budgeted.Source
import Isomorphism.Quartic.Model.Budgeted.Window
import Isomorphism.Quartic.Model.Table
import Isomorphism.Quartic.Model.Projection

/-!
# Graph execution with a variable internal call allowance

The user-facing polynomial uses the same exponent at every degree.
The table program, frame replay and ordinary projection are selected
before the two graph presentations. Only the proof of the bound uses
the family of numerical estimates for the terminal call counts.
-/

namespace GI.Quartic.Model

open GI.Bound GI.Faithful.Ordinary
open GI.Quartic.Exact.Funding (fixed Actions Capped)
open GI.RAM.QuarticProjection (OrdinaryResidual)

variable (base : Frame.Raised.Plan) (k : ℕ) (find w b : Monomial) (r : Tables.Rates)
    (main : GI.CFSG.Factors) (c : ℕ → Monomial) (A : Actions base k find w r c)
    (capped : Capped b c) (e : ℕ)

namespace Budgeted

variable {m : ℕ} {t : Tables.Rates} (hm : reserve t ≤ m)
    (Q : Large.Entry.Replay m (solvers base k find w b r main c A))
    (O : OrdinaryResidual (m+1)
      (ordinaries main (Frame.Quartic.Model.rules (fixed base k find w b r) k) e))

include capped in
theorem machine_window :
    HasWindow (layerProgram m t (Table.prepared 40 m t hm).code Q.code
      (projected main (Frame.Quartic.Model.rules (fixed base k find w b r) k) e O).code) :=
  entry_window (solvers base k find w b r main c A) e main (correct base k find w b r main c A)
    (priced base k find w b r main c A capped)
    ((reserve_min t).trans hm) (Table.prepared 40 m t hm) Q
    (projected main (Frame.Quartic.Model.rules (fixed base k find w b r) k) e O)

include capped hm Q O in
theorem uniform_of_machine : UniformQuarticGI :=
  (machine_window base k find w b r main c A capped e hm Q O).uniform

end Budgeted

include capped in
theorem budgeted (t : Tables.Rates)
    (Q : Large.Entry.Replay (reserve t) (Budgeted.solvers base k find w b r main c A))
    (O : OrdinaryResidual (reserve t+1)
      (ordinaries main (Frame.Quartic.Model.rules (fixed base k find w b r) k) e)) :
    HasWindow (layerProgram (reserve t) t (Table.prepared 40 (reserve t) t le_rfl).code Q.code
      (projected main (Frame.Quartic.Model.rules (fixed base k find w b r) k) e O).code) :=
  Budgeted.machine_window base k find w b r main c A capped e le_rfl Q O

end GI.Quartic.Model
