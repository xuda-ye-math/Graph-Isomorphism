import Isomorphism.Quartic.Affine.Principal.Result
import GIMachine.SingleExponential.Affine.Advance.Cost
import GIMachine.SingleExponential.Affine.Principal.Capacity
import GIReduce.Bound.SingleExponential.Inflation.Scale
import Isomorphism.SingleExponential.Affine.Advance.Interface
import Isomorphism.SingleExponential.Affine.Principal.Attach
import Isomorphism.SingleExponential.Affine.Principal.Build
import Isomorphism.SingleExponential.Affine.Principal.Ending
import Isomorphism.SingleExponential.Affine.Principal.Traverse
import Isomorphism.SingleExponential.Affine.Descent.Policy

/-!
# Controlled RAM realization of the principal reduction
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open Descent GI.RAM.Quartic.Aligned.Common GI.RAM.QuarticProjection.Inflation.Linear

variable {a i : ℕ} (H : ∀ d, GI.Simple.ExceptionalAut.{0} d a)

theorem Chain.singleExponentialTraverses (adv : SingleExponentialAdvances i H) (join : Assembles) : Chain.SingleExponentialTraverses H i := by
  obtain ⟨c,hc⟩ := advance_bound_singleExponential i a
  obtain ⟨b,hb⟩ := packed_bound_singleExponential i a
  exact Collect.singleExponentialTraverse H adv join (Collect.power c b)
    (fun z => Collect.tape_bound_singleExponential z H (hc z) (hb z))

theorem Chain.singleExponentialBuilds (adv : SingleExponentialAdvances i H) (join : Assembles) : Chain.SingleExponentialBuilds H i :=
  Chain.singleExponentialBuild H (Chain.singleExponentialTraverses H adv join)

theorem Ending.singleExponentialRuns (T : Ending a i) (adv : SingleExponentialAdvances i H) (join : Assembles)
    (r : T.SingleExponentialRuns) : SingleExponentialLinearRoutine (T.solver H) :=
  T.singleExponentialAttach H (Chain.singleExponentialBuilds H adv join) r

end GI.RAM.First.Quartic.Inflation.Affine.Principal
