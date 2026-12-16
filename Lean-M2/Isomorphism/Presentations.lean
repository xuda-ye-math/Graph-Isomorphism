import Isomorphism.Services
import GIReduce.Table.Fixed.Coordinates.Presentations

/-!
# Specialization to the strategy with internal coordinate search

The structural bound is uniform in the maximum degree. A single
simulation must realize the compressed replies of the assembled
strategy on all admissible inputs.
-/

namespace GI

open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Recognition

variable (p : Parameters) (r : Rates) (multiplicity a b : ℕ)
    (small : ∀ d, 5 ≤ d → Simple.SmallPresentations.{0} d (Scales.mk d).P a b)
    (services : ∀ d, 5 ≤ d → Services p d)
    (serviceCorrect : ∀ d hd, (services d hd).Correct)
    (servicePriced : ∀ d hd, (services d hd).Priced)

variable {ctx : Graph.Interface}

theorem tables_of_presentations :
    let M := strategyOfPresentations p r multiplicity a b small services serviceCorrect servicePriced
    ∀ d hd, (M.tables d hd).Correct ∧ (M.tables d hd).Priced := by
  intro M d hd
  exact ⟨M.tableCorrect d hd,M.tablePrice d hd⟩

theorem main_of_presentations (controller : Graph.Controller ctx)
    (simulation : Graph.Simulation ctx (strategyOfPresentations p r multiplicity a b small
      services serviceCorrect servicePriced)) :
    UniformGI :=
  main_of_services controller _ simulation

end GI
