import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import Isomorphism.Residual
import GITheory.Group.Classification.Explicit
import GIReduce.Table.Fixed.Prefix.Prime

/-!
# A structural hypothesis and the reduced projection service

Only the residual projection procedure receives a barrier without an
ambient-normal prime quotient. The explicit classification supplies the bound
without a permutation degree or an algorithm in the hypothesis.
-/

namespace GI

open GI.Faithful GI.Tables

variable (p : Parameters) (r : Rates) (k : ℕ)
    (S : ∀ d, 5 ≤ d → PrimeServices p d)
    (correct : ∀ d hd, (S d hd).Correct)
    (priced : ∀ d hd, (S d hd).Priced)
    {ctx : Graph.Interface}

section Residual

variable (b a : ℕ) (aut : ∀ d, 5 ≤ d → Simple.RemainingAut.{0} d b a)

def reducedStrategy : Graph.Strategy :=
  strategyOfPrime p r k (Tables.Residual.exponent b a)
    (fun d hd => (aut d hd).aut) S correct priced

theorem reduced_payload :
    let M := reducedStrategy p r k S correct priced b a aut
    ∀ (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
      (h : GammaHat d (listGroup w.body.1)) (_ : w.FaithfulFirst),
      listGroup (M.reply w hd h) = w.answer ∧
      (M.reply w hd h).length ≤ w.p * w.p ∧
      (M.raw w hd h).2 ≤ Budget 1 M.work.param (4 * M.work.size) w.encode.length d :=
  payload_of_prime p r k (Tables.Residual.exponent b a) (fun d hd => (aut d hd).aut)
    S correct priced

theorem main_of_prime (controller : Graph.Controller ctx)
    (sim : Graph.Simulation ctx (reducedStrategy p r k S correct priced b a aut)) :
    UniformGI :=
  main_of_services controller _ sim

end Residual

noncomputable def classifiedStrategy (h : GI.CFSG.Factors) : Graph.Strategy :=
  reducedStrategy p r k S correct priced 128 ((2 * GI.CFSG.rootExponent)^2) (fun _ _ => h.remaining)

theorem main_of_classification (h : GI.CFSG.Factors)
    (controller : Graph.Controller ctx)
    (sim : Graph.Simulation ctx (classifiedStrategy p r k S correct priced h)) :
    UniformGI :=
  main_of_prime p r k S correct priced 128 ((2 * GI.CFSG.rootExponent)^2) (fun _ _ => h.remaining) controller sim

end GI
