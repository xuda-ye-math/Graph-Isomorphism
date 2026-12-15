import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Lifts
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Presentation.Run
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Observation
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Fixed
import Isomorphism.First.Quartic.First.Linear.Jobs.Independent.Fourth

/-!
# Putting the fixed-label execution together

For each listed generator, read its slot motion, solve the prime-field
intertwining equations and take the fourth power. Agreement after
projection supplies the mixed calculation. Recovery then observes the
true action and returns the ordered reply of the installed table.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates Mixed.EvaluationRAM GI.Primitive GI.FiniteAlgebra.Transport
open scoped Classical

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace Point

variable {d : ℕ} (z : Point d) [Nontrivial z.M.V] (r : Fin z.C.lineRows.length)
    (j : z.Index r)

def routeAt := z.C.independentRoute z.main r ((z.evalCell r).D.ambient.get j)

def fourthAt : z.Operator :=
  (fourth z.M.powerBase.K ((z.C.independentMatrix_solves (z.routeAt r j)).equiv
    (z.C.independentMatrix_nonzero (z.routeAt r j)))).toLinearMap

end Point

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}
    [∀ i, Nontrivial (z i).M.V] (w : Shown Γ z)
    (r : ∀ i, Fin (z i).C.lineRows.length) (hr : Num Γ (fun i => (r i).val))

include w hr

theorem Shown.fourthAtTable (j : ∀ i, (z i).Index (r i))
    (hj : Num Γ (fun i => (j i).val)) :
    Spectral.Table Γ (fun i => (z i).C.scalarBasis) (fun i => (z i).M.fourthRows)
      (fun i => LinearMap.toMatrixAlgEquiv (z i).M.ambientFourthBasis
        ((z i).fourthAt (r i) (j i))) :=
  w.independentFourth (fun i => (z i).routeAt (r i) (j i))
    (w.ambientRoute r hr j hj)

theorem Shown.installedFeed (ok : ∀ i j, (z i).Agrees (r i) j ((z i).fourthAt (r i) j)) :
    Feed Γ (fun i => (z i).evalCell (r i)) := by
  let m := fun i => ((z i).evalCell (r i)).D.ambient.length
  refine w.feed r hr ?_
  refine w.fromAmbient r hr (fun i j => (z i).fourthAt (r i) j) ok ?_
  exact (w.atColumn m).fourthAtTable (fun a => r a.1) (hr.liftFin m)
    (fun a => a.2) (Num.finIndex Γ m)

theorem Shown.exactFixed (ok : ∀ i j, (z i).Agrees (r i) j ((z i).fourthAt (r i) j)) :
    Word Γ (fun i => Solvable.reply ((z i).restricted (r i)) ((z i).fixed (r i))) :=
  w.fixedWord r hr (w.installedFeed r hr ok) (w.evalRoster r hr)
    (fun i => (z i).reading (r i)) (w.restoreVisible r hr)

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
