import GITheory.FPT.Classification
import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Select

/-!
# Exposing the installed vector subroutine

The installed lookup uses the funded terminal tariff, the explicit
core walk, and the recursive split code. The equations here make the
choice of terminal procedure visible to the vector implementation.
-/

noncomputable section

namespace GI.Quartic.Model.Reduced.Installed

open GI.RAM GI.Quartic.OrdinaryRAM GI.Quartic.Large.Linear.Jobs
open GI.Faithful.Ordinary.Frame.Quartic
open GI.Faithful.Ordinary.Frame.Quartic.Model (plan width budgetGrants)
open GI.Quartic.Model.Installed (localPlan)
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal

variable (main : GI.CFSG.Factors)

variable {d : ℕ} {hd : 5 ≤ d}

theorem vector_rate (op : ℕ) (hd : 5 ≤ d) :
    AffineSolve.Uniform d (Row.publicRates op d) (Row.base op)
      (Row.time op) (Row.count op) :=
  ⟨rfl,rfl,fun _ h => Row.work_le op (Row.power op) hd h,
    fun _ h => Row.calls_le op (Row.power op) hd h⟩

abbrev vectorTerminal (a : Invocation (installedAt main d hd)) :
    Prepared.Terminal a.R (plan (localPlan base 0 0 d) 0) (width (localPlan base 0 0 d) 0) :=
  Threshold.fromTables (installedAt main d hd).S (installedAt main d hd).h.paths
    (budgetGrants base 0 Relative.corePrice (Model.Installed.work 0)
      (Model.Installed.calls 0 d) (Model.Installed.rates 0) a.j)
    (Row.provider 0 hd) (vector_rate 0 hd)

theorem vector_of_branches {ok : Regular.Layers.Source → Prop} (play : Visible.Plays ok)
    (terminal : ∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)),
      VectorRAM.Ends a (vectorTerminal main a) ok)
    (split : ∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)),
      VectorRAM.Splits a ok) :
    ScriptFor main .vector := by
  apply vector_of_service main play
  intro d hd a
  refine VectorRAM.serves a
    (budgetGrants base 0 Relative.corePrice (Model.Installed.work 0)
      (Model.Installed.calls 0 d) (Model.Installed.rates 0) a.j)
    (vectorTerminal main a) ?_ (terminal d hd a) (split d hd a)
  dsimp only [Invocation.I,installedAt,OrdinaryRAM.install,Model.Installed.sources,vectorTerminal,
    Prepared.inputs,Prepared.withTables,Inputs.ofVectors]

end GI.Quartic.Model.Reduced.Installed

