import GIReduce.Table.Fixed.Power.Search
import GIReduce.Table.Fixed.Merge.Graph
import GIReduce.Table.Fixed.Estimates.Outer

/-!
# A graph strategy from a variable outer-degree bound

At image exponent k, the affine traversal accepts every abelian mass
bound N^(k+4). In particular, an outer-degree bound of exponent c
suffices at exponent 10 + 2c or any larger exponent. This removes the
fixed exponent-three linear assumption from this version of the
strategy.
-/

namespace GI.Tables.Fixed.Power

variable {d k c : ℕ} {r : Rates} (I : Search d k) (L : Large r d k) (hd : 1 ≤ d)

def finalRates (r : Rates) (k : ℕ) := rates (searchRates (Large.rates r k) k) (k+3)

def service : PrimitiveService (finalRates r k) d k :=
  search I (L.merge hd) hd

theorem service_correct (hl : L.Correct) : (service I L hd).Correct :=
  search_correct _ _ _ (L.merge_correct hd hl)

theorem service_priced (hi : I.Priced r)
    (ha : Mass (upper I (Large.rates r k)) (k+3)) (hl : L.Priced) :
    (service I L hd).Priced :=
  search_priced _ _ _ (Search.priced_large hi) ha (L.merge_priced hd hl)

theorem of_outer (bound : Simple.OuterDegree.{0} c) (hk : 10 + 2*c ≤ k) (A : Affine d k) :
    Mass A (k+3) := by
  intro x F h
  have hn := x.min_size
  exact (sizes_of_outer_degree bound x (A.series x F h)).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

end GI.Tables.Fixed.Power

namespace GI

open GI.Faithful GI.Tables

variable (p : Parameters) (r : Rates) (multiplicity k : ℕ)
    (search : ∀ d, 5 ≤ d → Fixed.Search d k)
    (large : ∀ d, 5 ≤ d → Fixed.Large r d k)
    (services : ∀ d, 5 ≤ d → Services p d)
    (searchPriced : ∀ d hd, (search d hd).Priced r)
    (mass : ∀ d hd, Fixed.Power.Mass
      (Fixed.Power.upper (search d hd) (Fixed.Large.rates r k)) (k+3))
    (largeCorrect : ∀ d hd, (large d hd).Correct)
    (largePriced : ∀ d hd, (large d hd).Priced)
    (serviceCorrect : ∀ d hd, (services d hd).Correct)
    (servicePriced : ∀ d hd, (services d hd).Priced)

def strategyOfPower : Graph.Strategy :=
  strategyOfPrimitive p (Fixed.Power.finalRates r k) multiplicity k
    (fun d hd => Fixed.Power.service (search d hd) (large d hd) (by omega)) services
    (fun d hd => Fixed.Power.service_correct _ _ _ (largeCorrect d hd))
    (fun d hd => Fixed.Power.service_priced _ _ _ (searchPriced d hd) (mass d hd)
      (largePriced d hd)) serviceCorrect servicePriced

variable {c : ℕ} (bound : Simple.OuterDegree.{0} c) (hk : 10 + 2*c ≤ k)

def strategyOfOuter : Graph.Strategy :=
  strategyOfPower p r multiplicity k search large services searchPriced
    (fun _ _ => Fixed.Power.of_outer bound hk _) largeCorrect largePriced serviceCorrect servicePriced

theorem payload_of_outer :
    let M := strategyOfOuter p r multiplicity k search large services searchPriced
      largeCorrect largePriced serviceCorrect servicePriced bound hk
    ∀ (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
      (h : GammaHat d (listGroup w.body.1)) (_ : w.FaithfulFirst),
      listGroup (M.reply w hd h) = w.answer ∧
      (M.reply w hd h).length ≤ w.p * w.p ∧
      (M.raw w hd h).2 ≤ Budget 1 M.work.param (4 * M.work.size) w.encode.length d := by
  intro M d hd w h hf
  exact ⟨(M.correct hd w h hf).1, (M.correct hd w h hf).2, M.price hd w h⟩

end GI
