import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Routes
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Motions
import Isomorphism.Enumeration.Chief.Columns.Term

/-!
# A route for every ambient generator

The index of a generator is the sole additional input to the
motion reader. Lifting the row and its generators under this index
lets the independent word routine run uniformly across the list.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open Mixed.EvaluationRAM.Header

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
attribute [local irreducible] Frame.Chief.letterCount

set_option maxHeartbeats 900000

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}
    [∀ i, Nontrivial (z i).M.V] {r : ∀ i, (z i).Row}

theorem Parsed.allRoutes (h : Parsed Γ z r)
    (s : PermList Γ (fun i => ((z i).atom (r i)).gens.map ((z i).rowAct (r i))))
    (g : ∀ i, ((z i).atom (r i)).group)
    (a : Indexed Γ (fun i => (z i).evalCell (r i) (g i))) :
    ∃ f : ∀ x : Σ i, (z i).Index (r i) (g i), ((z x.1).atom (r x.1)).Routing
      ((z x.1).termAt (r x.1) (g x.1) x.2),
      VisibleRouting (Γ.bindFin fun i => ((z i).evalCell (r i) (g i)).D.ambient.length)
        (fun x => z x.1) (fun x => r x.1)
        (fun x => (z x.1).termAt (r x.1) (g x.1) x.2) f := by
  let m := fun i => ((z i).evalCell (r i) (g i)).D.ambient.length
  have sg := s.liftFin m
  exact (h.liftFin m).routing sg (fun x => g x.1)
    (fun x => (z x.1).termAt (r x.1) (g x.1) x.2) a.motions

end GI.RAM.First.Quartic.Inflation.Affine.Terminal

end
