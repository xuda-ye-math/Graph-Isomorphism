import GIReduce.Table.Fixed.Prefix.Ordinary
import GIReduce.Bound.Layers.Services

/-!
# Graph strategy after the normal layer search

The residual projected problem has a large normal layer, supplied
by explicit generators. The remaining cut, trivial-top and direct
procedures have their original conditional contracts.
-/

namespace GI

open GI.Faithful GI.Tables

variable (p : Parameters) (r : Rates) (multiplicity a : ℕ)
    (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)
    (services : ∀ d, 5 ≤ d → LayerServices p d)
    (serviceCorrect : ∀ d hd, (services d hd).Correct)
    (servicePriced : ∀ d hd, (services d hd).Priced)

def strategyOfLayers : Graph.Strategy :=
  strategyOfOrdinary (p.withLayers r.operation) r multiplicity a aut
    (fun d hd => (services d hd).lowered (serviceCorrect d hd) r.operation)
    (fun d hd => (services d hd).correct (serviceCorrect d hd))
    (fun d hd => (services d hd).priced (serviceCorrect d hd) (servicePriced d hd))

theorem payload_of_layers :
    let M := strategyOfLayers p r multiplicity a aut services serviceCorrect servicePriced
    ∀ (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
      (h : GammaHat d (listGroup w.body.1)) (_ : w.FaithfulFirst),
      listGroup (M.reply w hd h) = w.answer ∧
      (M.reply w hd h).length ≤ w.p * w.p ∧
      (M.raw w hd h).2 ≤ Budget 1 M.work.param (4 * M.work.size) w.encode.length d := by
  intro M d hd w h hf
  exact ⟨(M.correct hd w h hf).1, (M.correct hd w h hf).2, M.price hd w h⟩

end GI
