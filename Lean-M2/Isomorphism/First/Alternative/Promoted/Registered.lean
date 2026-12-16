import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import Isomorphism.First.Alternative.Promoted.Parameters
import Isomorphism.First.Registered

/-!
# Specialization to the existing registered solver

The projection, direct solver and table family of the registered
strategy carry over. The two ordinary invocations still use the same
linear and matching prefix and the same structural continuation.
-/

noncomputable section
namespace GI.Graph.FirstPlans.Alternative.Promoted

open GI.Faithful GI.Tables GI.Faithful.Ordinary.Exact.Unrestricted

variable (c : Ordinary.Rules) (r : Rates) (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Exact.Registered c d hd (h.aut (d := d)).order)
    (hc : ∀ d hd, (ordinary d hd).Correct) (hp : ∀ d hd, (ordinary d hd).Priced)

def rules := (Ordinary.Matching.rules c r modelExponent (affineExponent c.index)).withLinear
  r.operation

theorem registered_fields :
    let M := registeredStrategy c r h ordinary hc hp
    M.params = parameters (rules c r) r.operation M.params.layers M.params.direct := by
  intro M
  unfold M registeredStrategy
  exact solver_fields _ _ _ _ _ _ _ _ _ _ _ _ _

def registered (pick : TerminalSelector := initialSelector) : Family :=
  attach (registeredStrategy c r h ordinary hc hp) (rules c r) r.operation
    (fun d hd => Ordinary.Exact.Registered.lower r hd h.aut (ordinary d hd)
      (modelAffine h d c.index) (modelAffine_priced h d c.index))
    (fun d hd => Ordinary.Exact.Registered.lower_correct r hd h.aut _ _ _ (hc d hd))
    (fun d hd => Ordinary.Exact.Registered.lower_priced r hd h.aut _ _ _ (hp d hd))
    (registered_fields c r h ordinary hc hp) pick

theorem registered_unchanged (pick : TerminalSelector := initialSelector) :
    let M := registeredStrategy c r h ordinary hc hp
    let N := (registered c r h ordinary hc hp pick).strategy
    N.params = M.params ∧ N.rates = M.rates ∧ N.tables = frameTables r h ∧
      N.multiplicity = M.multiplicity ∧
      ∀ d hd, HEq (N.services d hd).projection (M.services d hd).projection ∧
        HEq (N.services d hd).direct (M.services d hd).direct := by
  unfold registered
  apply unchanged

end GI.Graph.FirstPlans.Alternative.Promoted
