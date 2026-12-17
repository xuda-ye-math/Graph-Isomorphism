import GIReduce.Table.Fixed.Primitive
import GIReduce.Table.Primitive.Strategy

/-!
# A graph strategy via fixed chief series

The provider sees group data only. The merge service is called on one
nonabelian chief factor at a time, and every table intersection still
uses the original group as base. The bounds concern the reduction's own
work and the previously specified intersection services.
-/

namespace GI

open GI.Faithful GI.Tables

variable (p : Parameters) (r : Rates) (multiplicity imageExponent : ℕ)
    (provider : ∀ d, 5 ≤ d → Fixed.Provider d imageExponent)
    (merge : ∀ d, 5 ≤ d → Fixed.Merge r d)
    (services : ∀ d, 5 ≤ d → Services p d)
    (providerPrice : ∀ d hd, (provider d hd).Priced r)
    (abelianBound : ∀ d hd, (provider d hd).AbelianBound)
    (multiplicityBound : ∀ d hd, (provider d hd).MultiplicityBound)
    (mergeCorrect : ∀ d hd, (merge d hd).Correct)
    (mergePriced : ∀ d hd, (merge d hd).Priced)
    (serviceCorrect : ∀ d hd, (services d hd).Correct)
    (servicePriced : ∀ d hd, (services d hd).Priced)

def strategyOfFixed : Graph.Strategy :=
  strategyOfPrimitive p (Fixed.rates r) multiplicity imageExponent
    (fun d hd => Fixed.primitive (provider d hd) (merge d hd) (by omega)) services
    (fun d hd => Fixed.primitive_correct _ _ _ (mergeCorrect d hd))
    (fun d hd => Fixed.primitive_priced _ _ _ (providerPrice d hd) (abelianBound d hd)
      (multiplicityBound d hd) (mergePriced d hd)) serviceCorrect servicePriced

theorem payload_of_fixed :
    let M := strategyOfFixed p r multiplicity imageExponent provider merge services
      providerPrice abelianBound multiplicityBound mergeCorrect mergePriced serviceCorrect servicePriced
    ∀ (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
      (h : GammaHat d (listGroup w.body.1)) (_ : w.FaithfulFirst),
      listGroup (M.reply w hd h) = w.answer ∧
      (M.reply w hd h).length ≤ w.p * w.p ∧
      (M.raw w hd h).2 ≤ Budget 1 M.work.param (4 * M.work.size) w.encode.length d := by
  intro M d hd w h hf
  exact ⟨(M.correct hd w h hf).1, (M.correct hd w h hf).2, M.price hd w h⟩

end GI
