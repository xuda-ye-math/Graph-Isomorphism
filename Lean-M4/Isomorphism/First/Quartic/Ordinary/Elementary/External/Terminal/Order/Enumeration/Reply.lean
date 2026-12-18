import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Transversal
import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Generators
import GIMachine.Quartic.Solvable.Selection.Cosets

/-!
# Evaluating every coset of the mixed subgroup

Subgroup membership gives a test for equality in the quotient. The
index bound gives a polynomial limit on the transversal computation.
Only the subgroup test and branch computation are specific to the
mixed decomposition.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Position.Batches GI.FiniteAlgebra.Dispatch

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}
    [∀ i, Nontrivial (z i).M.V] (w : Shown Γ z)
    (r : ∀ i, (z i).Row) (hr : Num Γ (fun i => (r i).val))
    (l : Labels Γ z)
    (hm : GI.RAM.First.Affine.Chart.Seed.Matches Γ
      (fun i => cosets ((z i).atom (r i)).display.K) (fun _ => QuotientGroup.mk 1)
      (fun i => (z i).rowAct (r i)))

include w hr l hm

theorem Shown.tails :
    PermList Γ (fun i => ((z i).tails (r i)).map ((z i).rowAct (r i))) := by
  exact Solvable.Selection.tails_word (J := fun i => ((z i).atom (r i)).group)
    (n := fun i => (z i).m) (b := fun i => (z i).M.dimension^838) (fun i => ((z i).atom (r i)).display.K)
    (fun i => (z i).rowAct (r i)) (fun i => ((z i).atom (r i)).gens)
    (fun i => ((z i).atom (r i)).display.rowMember)
    (fun i => ((z i).atom (r i)).display.rowMember_iff)
    w.data.degree (Cap.fixed_power w.data.dimension 838) (w.generatorsOfLabels r hr l)
    (fun i => ((z i).atom (r i)).display.index) hm

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
