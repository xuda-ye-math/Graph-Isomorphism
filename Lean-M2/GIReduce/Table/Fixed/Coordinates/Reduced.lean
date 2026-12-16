import GIReduce.Table.Fixed.Coordinates.Presentations
import GIReduce.Bound.Small.Services

/-!
# Graph payload strategy with automatic intersection branches

Only the large residual problems need external intersection
algorithms. The newly included work is charged using the same
operation exponent as the table implementation.
-/

namespace GI

open GI.Faithful GI.Tables GI.Tables.Fixed

variable (p : Parameters) (r : Rates) (multiplicity a b : ℕ)
    (small : ∀ d, 5 ≤ d → Simple.SmallPresentations.{0} d (Scales.mk d).P a b)
    (services : ∀ d, 5 ≤ d → Remaining p d)
    (serviceCorrect : ∀ d hd, (services d hd).Correct)
    (servicePriced : ∀ d hd, (services d hd).Priced)

def strategyOfLargeIntersections : Graph.Strategy :=
  strategyOfPresentations (p.withTests r.operation) r multiplicity a b small
    (fun d hd => (services d hd).extend r.operation)
    (fun d hd => (services d hd).correct (serviceCorrect d hd))
    (fun d hd => (services d hd).priced hd (servicePriced d hd))

theorem payload_of_large_intersections :
    let M := strategyOfLargeIntersections p r multiplicity a b small services serviceCorrect servicePriced
    ∀ (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
      (h : GammaHat d (listGroup w.body.1)) (_ : w.FaithfulFirst),
      listGroup (M.reply w hd h) = w.answer ∧
      (M.reply w hd h).length ≤ w.p * w.p ∧
      (M.raw w hd h).2 ≤ Budget 1 M.work.param (4 * M.work.size) w.encode.length d := by
  intro M d hd w h hf
  exact ⟨(M.correct hd w h hf).1, (M.correct hd w h hf).2, M.price hd w h⟩

end GI
