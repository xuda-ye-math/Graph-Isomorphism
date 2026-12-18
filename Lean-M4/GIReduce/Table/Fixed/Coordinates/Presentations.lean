import GIReduce.Table.Fixed.Coordinates.Search

/-!
# Graph payloads from small simple presentations and intersection services

The chief-series provider, the section search and all coordinate
construction now run internally. The structural hypothesis concerns
only the orders and generating ranks of simple groups. The remaining
algorithmic service is the intersection service shared by the tables.
-/

namespace GI

open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Recognition

variable (p : Parameters) (r : Rates) (multiplicity a b : ℕ)
    (small : ∀ d, 5 ≤ d → Simple.SmallPresentations.{0} d (Scales.mk d).P a b)
    (services : ∀ d, 5 ≤ d → Services p d)
    (serviceCorrect : ∀ d hd, (services d hd).Correct)
    (servicePriced : ∀ d hd, (services d hd).Priced)

def strategyOfPresentations : Graph.Strategy :=
  strategyOfFinder p (supplement r (Work.extra r)) multiplicity (14 + 3 * (26 + b + a * b))
    a b (Nat.le_add_right _ _) small (fun d _ => Work.search r d) services
    (fun _ _ => Work.priced r) serviceCorrect servicePriced

theorem payload_of_presentations :
    let M := strategyOfPresentations p r multiplicity a b small services serviceCorrect servicePriced
    ∀ (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
      (h : GammaHat d (listGroup w.body.1)) (_ : w.FaithfulFirst),
      listGroup (M.reply w hd h) = w.answer ∧
      (M.reply w hd h).length ≤ w.p * w.p ∧
      (M.raw w hd h).2 ≤ Budget 1 M.work.param (4 * M.work.size) w.encode.length d := by
  intro M d hd w h hf
  exact ⟨(M.correct hd w h hf).1, (M.correct hd w h hf).2, M.price hd w h⟩

end GI
