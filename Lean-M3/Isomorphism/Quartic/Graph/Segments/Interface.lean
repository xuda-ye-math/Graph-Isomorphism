import Isomorphism.Quartic.Graph.Lower.Stages
import GIMachine.First.Quartic.Segments.Code

/-!
# Local correctness obligations for a queued child

A valid job supplies two independent executions. The first returns a
grid of constraints. Prepending the second payload gives a complete
child input with its own controller tag. Neither execution can observe
a particular value of the suspended return stack.
-/

namespace GI.Quartic.Table.Lower.Segments

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Affine GI.RAM.First.Sweep GI.Tables

abbrev Request {r : Rates} (j : Case r) := j.Inner.Request j.extended j.t

def Valid (deg k : ℕ) {r : Rates} (I : Block) (j : Case r) (C : Control.Code)
    (N : ℕ) (a : Task (Request j)) : Prop :=
  match a.item with
  | none => a.reply = [false] ∧ a.log = []
  | some (u,v) =>
    ∃ (z : Bits) (qs rs : List (Request j)) (p q : ℕ),
      a.log = qs ++ rs ∧ p + q ≤ a.fee ∧ z.length ≤ N ∧
      (∀ t, (localPort (deg+15)).prepared j.d t →
        t.reg (30+deg) = Orbits.bits j.w j.h j.hf →
        t.reg (42+deg) = (adjustInput j.x).reverse →
        LocalRun (j.port k) I (t.set 0 u) (t.set 0 z) qs p) ∧
      (∀ t, j.Ready deg t →
        Control.Moves deg C (j.port k) (t.set 0 (v ++ z))
          (t.set 0 (Control.back a.reply)) rs q)

end GI.Quartic.Table.Lower.Segments
