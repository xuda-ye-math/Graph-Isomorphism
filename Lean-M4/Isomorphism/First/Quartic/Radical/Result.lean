import Isomorphism.First.Quartic.Radical.Source
import GIMachine.First.Quartic.LabelScheme.Result
import Isomorphism.First.Quartic.LabelStack.Result

/-!
# The transitive RAM program for the quartic table solver

A single family of programs works across all degrees, graphs, and
transitive row tables. Its fixed register reserve leaves room for
the enclosing orbit sweep. No plan compiler or interpreter is supplied
by the caller.
-/

noncomputable section

namespace GI.Quartic.Table.Transitive

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.Graph.FirstPlans.Frame.Layers.Active.LabelStack
open GI.RAM.First.Quartic GI.Tables

theorem run (r : Rates) :
    ∃ width, ∀ deg k, deg + width ≤ k →
      Nonempty (SingleBlock deg k (Layers.Quartic.headerSpec r)) :=
  uniform r LabelScheme.transform LabelScheme.native Problem.run

def width (r : Rates) := max 19 (run r).choose

theorem room (r : Rates) : 19 ≤ width r := le_max_left _ _

def block (r : Rates) {deg k : ℕ} (hk : deg + width r ≤ k) :
    SingleBlock deg k (Layers.Quartic.headerSpec r) :=
  Classical.choice ((run r).choose_spec deg k ((Nat.add_le_add_left (le_max_right _ _) _).trans hk))

end GI.Quartic.Table.Transitive
