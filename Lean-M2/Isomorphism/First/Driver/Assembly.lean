import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import Isomorphism.First.Driver.Program
import Isomorphism.First.Registered

/-!
# A registered graph algorithm from local intersection intervals

The graph code and the table caller are linked to one stack program.
The existing correctness and branching theorems for the intersection
plans discharge all global recursion hypotheses of the stack theorem.
-/

namespace GI.Graph.FirstPlans

open GI.Faithful

def drivers (M : FirstPlans) : Drivers :=
  fun d hd => (M.services d hd).passes.stage.driver

def Intersections.stack {inner : Interface} (M : Strategy) (K : Stack inner M.first.drivers) :
    Intersections inner M.first.services :=
  Intersections.direct M K.program (K.A + 11)
    (K.k + 1 + 8*(M.params.price.calls.param + M.params.price.calls.size))
    (fun d hd x s hs hi =>
      K.execute (a := M.params.price.calls.param) (b := M.params.price.calls.size)
        (fun d hd => (M.services d hd).correct (M.serviceCorrect d hd))
        (fun d hd => (M.services d hd).branches hd (M.serviceCorrect d hd) (M.servicePrice d hd))
        d hd x s hs hi)

end GI.Graph.FirstPlans

namespace GI

open GI.Faithful GI.Tables GI.Graph.FirstPlans

variable (c : Ordinary.Rules) (r : Rates)
    (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Exact.Registered c d hd (h.aut (d := d)).order)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)

theorem main_of_models_and_stack {ctx inner : Graph.Interface}
    (controller : Graph.Controller ctx)
    (caller : Caller ctx inner (frameTables r h))
    (localCode : Stack inner (registeredPlans c r h ordinary correct priced).drivers) :
    UniformGI :=
  main_of_models_and_linkedRegisters c r h ordinary correct priced controller caller
    (Intersections.stack (registeredStrategy c r h ordinary correct priced) localCode)

end GI
