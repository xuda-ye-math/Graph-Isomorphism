import Isomorphism.Services
import GIReduce.Table.Residual
import GIReduce.Table.Fixed.Prefix.Ordinary

/-!
# Specialization after reducing the table and intersection assumptions

The structural input is a uniform order bound on automorphism groups
of the remaining large simple groups. The four intersection services
are required only after explicit tests. The projection algorithm
receives only ordinary inputs with the cyclic list empty.
The RAM simulation must implement this particular strategy.
-/

namespace GI

open GI.Faithful GI.Tables

variable (p : Parameters) (r : Rates) (multiplicity b a : ℕ)
    (aut : ∀ d, 5 ≤ d → Simple.RemainingAut.{0} d b a)
    (services : ∀ d, 5 ≤ d → OrdinaryServices p d)
    (serviceCorrect : ∀ d hd, (services d hd).Correct)
    (servicePriced : ∀ d hd, (services d hd).Priced)

def strategyOfResidual : Graph.Strategy :=
  strategyOfOrdinary p r multiplicity (Tables.Residual.exponent b a) (fun d hd => (aut d hd).aut)
    services serviceCorrect servicePriced

theorem payload_of_residual :
    let M := strategyOfResidual p r multiplicity b a aut services serviceCorrect servicePriced
    ∀ (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
      (h : GammaHat d (listGroup w.body.1)) (_ : w.FaithfulFirst),
      listGroup (M.reply w hd h) = w.answer ∧
      (M.reply w hd h).length ≤ w.p * w.p ∧
      (M.raw w hd h).2 ≤ Budget 1 M.work.param (4 * M.work.size) w.encode.length d :=
  payload_of_ordinary p r multiplicity (Tables.Residual.exponent b a) (fun d hd => (aut d hd).aut)
    services serviceCorrect servicePriced

variable {ctx : Graph.Interface}

theorem main_of_residual (controller : Graph.Controller ctx)
    (simulation : Graph.Simulation ctx (strategyOfResidual p r multiplicity b a aut
      services serviceCorrect servicePriced)) :
    UniformGI :=
  main_of_services controller _ simulation

end GI
