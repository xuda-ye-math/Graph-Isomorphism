import GITheory.FPT.Classification
import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Ordered.Replay
import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Small.Merge

/-!
# The remaining vector algorithms after the small terminal

The installed vector script now uses only the common core search,
the split transcript and the affine transcript on overflow. Point
order, threshold comparison and small-index transport are provided
by the preceding proofs.
-/

noncomputable section

namespace GI.Quartic.Model.Reduced.Installed

open GI.RAM GI.Quartic.OrdinaryRAM GI.Quartic.Large.Linear.Jobs
open GI.Faithful.Ordinary.Frame.Quartic
open GI.Faithful.Ordinary.Frame.Quartic.Model (plan width budgetGrants)
open GI.Quartic.Model.Installed (localPlan)
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal

variable (main : GI.CFSG.Factors)

open GI.Quartic.Large.Linear.Jobs.VectorRAM

theorem vector_allowed {d : ℕ} {hd : 5 ≤ d} (a : Invocation (installedAt main d hd)) :
    VectorRAM.Serves a (VectorRAM.Allowed (Endgame.actual main)) := by
  refine VectorRAM.serves a
    (budgetGrants base 0 Relative.corePrice (Model.Installed.work 0)
      (Model.Installed.calls 0 d) (Model.Installed.rates 0) a.j)
    (vectorTerminal main a) ?_ ?_ (allows_split a)
  · dsimp only [Invocation.I,installedAt,OrdinaryRAM.install,Model.Installed.sources,
      vectorTerminal,Prepared.inputs,Prepared.withTables,Inputs.ofVectors]
  intro y s h
  exact .inl ⟨⟨d,hd,a,y,s,h⟩,rfl⟩

theorem vector_of_overflow (walk : VectorRAM.Core.Computes)
    (large : Endgame.Overflow main) (divide : VectorRAM.Division) :
    ScriptFor main .vector := by
  refine ⟨Ordered.Used (Endgame.actual main),
    Ordered.play walk (Endgame.choose Endgame.small_terminal large) divide,?_⟩
  intro d hd a z hz live tag
  obtain ⟨l,trace,ok⟩ := (vector_allowed main a).dispatch z hz live tag
  exact ⟨l,trace,ok,Ordered.packet a (vector_order main a) hz tag⟩

end GI.Quartic.Model.Reduced.Installed

