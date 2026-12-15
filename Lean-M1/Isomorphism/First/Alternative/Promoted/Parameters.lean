import Isomorphism.First.Alternative.Promoted.Transport
import GIReduce.Table.Fixed.Prefix.ExactFrames

/-!
# Tracking the price fields of the graph construction

Window and projection services change two numerical fields.
The last test wrapper enlarges the two work prices but leaves
both request domains unchanged.
-/

namespace GI.Graph.FirstPlans.Alternative.Promoted

open GI.Faithful GI.Faithful.Ordinary.Exact.Unrestricted

def settings (p : Parameters) (e a b k : ℕ) :=
  (((Inflated.parameters (Faithful.Window.parameters p a k e) a b e).withOrdinary
    e).withPowers e).withTests e

private theorem record (p : Parameters) (e a b k : ℕ) :
    let q := settings p e a b k
    q = { p.withTests e with layers := q.layers, direct := q.direct } := by
  unfold settings Parameters.withTests Parameters.withPowers Parameters.withOrdinary
    Inflated.parameters Faithful.Window.parameters
  rfl

theorem settings_eq (c : Ordinary.Rules) (e a b k : ℕ) :
    let q := settings (c.parameters e) e a b k
    q = parameters c e q.layers q.direct :=
  record _ _ _ _ _

variable (c : Ordinary.Rules) (r : Tables.Rates) (m a b k : ℕ)
    (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)
    (price : Faithful.Window.Bridge.algorithm.Priced k)
    (ordinary : ∀ d, 5 ≤ d → Ordinary.Exact.Solver c d)
    (correct : ∀ d hd, (ordinary d hd).Correct)
    (priced : ∀ d hd, (ordinary d hd).Priced)
    (affine : ∀ d, 5 ≤ d → Inflated.AffineSolver d c.index)
    (bounded : ∀ d hd, (affine d hd).Priced b)

theorem solver_settings :
    (strategyOfExactSolvers c r m a b k aut price ordinary correct priced affine bounded).params =
      settings (c.parameters r.operation) r.operation a b k := rfl

theorem solver_fields :
    let M := strategyOfExactSolvers c r m a b k aut price ordinary correct priced affine bounded
    M.params = parameters c r.operation M.params.layers M.params.direct := by
  intro M
  unfold M
  rw [solver_settings]
  exact settings_eq c r.operation a b k

end GI.Graph.FirstPlans.Alternative.Promoted
