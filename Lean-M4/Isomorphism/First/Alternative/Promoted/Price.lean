import GITheory.FPT.Classification
import GITheory.FPT.Estimates
import Isomorphism.First.Alternative.Promoted.Registered
import Isomorphism.First.Alternative.Window

/-!
# Preservation of the recursive and table prices

These identities compare majorants. The concrete dialogues of the
two strategies can differ because one always uses the exact frames.
The machine coefficients also depend on the supplied programs.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Alternative.Promoted

private theorem same {M N : Strategy} (e : ℕ) (hp : N.params = M.params)
    (hr : N.rates = M.rates) :
    N.params.branch = M.params.branch ∧
      intersectionWork N e = intersectionWork M e ∧
      work N.rates (intersectionWork N e) = work M.rates (intersectionWork M e) := by
  have hw : intersectionWork N e = intersectionWork M e := by
    unfold intersectionWork
    rw [hp]
  rw [hp,hw,hr]
  exact ⟨rfl,rfl,rfl⟩

open GI.Faithful GI.Tables

variable (c : Ordinary.Rules) (r : Rates) (h : GI.CFSG.Factors)
    (ordinary : ∀ d (hd : 5 ≤ d), Ordinary.Exact.Registered c d hd (h.aut (d := d)).order)
    (hc : ∀ d hd, (ordinary d hd).Correct) (hp : ∀ d hd, (ordinary d hd).Priced)

theorem rates (e : ℕ) (pick : TerminalSelector := initialSelector) :
    let M := registeredStrategy c r h ordinary hc hp
    let N := (registered c r h ordinary hc hp pick).strategy
    N.params.branch = M.params.branch ∧
      intersectionWork N e = intersectionWork M e ∧
      work N.rates (intersectionWork N e) = work M.rates (intersectionWork M e) := by
  have hv := registered_unchanged c r h ordinary hc hp pick
  exact same e hv.1 hv.2.1

end GI.Graph.FirstPlans.Alternative.Promoted
