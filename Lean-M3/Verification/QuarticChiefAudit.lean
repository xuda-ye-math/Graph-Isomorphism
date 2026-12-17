import GITheory.FPT.Classification
import GIReduce.Vector.Affine.Quartic.Ticket
import GIReduce.Vector.Affine.Quartic.Capacity

/-!
# Chief search, restriction and ticket checks

The series and the table below are built from the supplied action.
The counters include every interrupted scan. The cell count and ticket
prices hold for arbitrary replies. Correctness only needs validity at
the requests actually asked.
-/

namespace GI.Verify.QuarticChief

open GI.Vector.Affine.Frame

section Search

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (hs : N.action.Simple) (hn : 0 < N.dimension)

theorem search :
    let D := Chief.descend N hs hn
    let C := D.series
    D.restarts ≤ Nat.log 2 N.dimension ∧
    C.n ≤ Fintype.card P ^ 2 ∧
    (C.level 0).group = ⊥ ∧ (C.level (Fin.last C.n)).group = ⊤ ∧
    (∀ i, ChiefStep (C.lower i).group (C.upper i).group) ∧
    (∀ i, D.last.child.action.layerCenter (C.level i).group =
      D.last.child.action.intertwiners ⊤) := by
  let D := Chief.descend N hs hn
  exact ⟨D.depth,D.series_length,D.series.first,D.series.last,D.series.step,D.series.center⟩

theorem counters {s : ℕ} (h : N.Bounds s) :
    let D := Chief.descend N hs hn
    D.inspections = D.rounds + (D.restarts + 1) ∧
    D.rounds + D.inspections + D.steps + D.refinements ≤ s ^ 33 := by
  let D := Chief.descend N hs hn
  exact ⟨D.checks,D.charge_bound h⟩

theorem all_cells (hd : 5 ≤ d) (main : GI.CFSG.Factors)
    (hg : GammaHat d N.G) (v w : N.V) :
    let D := Chief.descend N hs hn
    let L := D.series.quarticTable hd main (D.last.group_bound hg)
    ∀ f, ((D.last.batch v w).requests f).length * L.engine.calls ≤ N.action.weight ^ 8 := by
  let D := Chief.descend N hs hn
  exact fun f => D.cells v w f (D.series.quarticTable hd main (D.last.group_bound hg))

end Search

section Ticket

open GI.Bound GI.Tables GI.Faithful GI.Faithful.Ordinary
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.Completion
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d a k : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Ordinary.Frame j}
    {q : Rules} {r : Rates}

theorem ticket (he : F.Exact) (H : Matching.Support q r Available.extent j)
    (U : Matching.Support q r (Matching.extent a) j) (T : Tables.Reduction r d)
    (main : GI.CFSG.Factors) (hT : T.Correct) (hp : T.Priced)
    (x : Call F hd k) (t : Ticket.Top x) (y : t.frame.VectorPair) (f : F.ShortAnswers q) :
    let Q := Ticket.quartic he H U T main x t y
    Ordinary.Frame.Raised.TopService.Confined Q ∧
    (Ordinary.Frame.ValidShort f Q → y.Good (Q.run f)) ∧
    Q.localCost f ≤ (Ticket.quarticWork r a).eval (2 ^ (d ^ 4)) j.measure ∧
    (Q.requests f).length ≤ (Ticket.quarticCalls r a).eval (Scales.mk d).P j.measure :=
  ⟨Ticket.quartic_confined he H U T main x t y,
    Ticket.quartic_correct he H U T main hT hp x t y f,
    Ticket.quartic_priced he H U T main hp x t y f⟩

end Ticket

#print axioms Chief.search
#print axioms Chief.descend
#print axioms search
#print axioms counters
#print axioms all_cells
#print axioms ticket

end GI.Verify.QuarticChief
