import Isomorphism.First.Alternative.Promoted.Strategy

/-!
# Transporting a strategy along its parameter record

All numerical projections are kept abstract when changing the
service types. This lets the graph strategy retain its original
tables and rates without evaluating the potentially large constants.
-/

noncomputable section
namespace GI.Graph.FirstPlans.Alternative.Promoted

open GI.Faithful GI.Faithful.Ordinary.Exact.Unrestricted

variable {d : ℕ} {p q : Parameters} (eq : p = q) (S : Services p d)

def transport : Services q d := eq ▸ S

theorem transport_correct (h : S.Correct) : (transport eq S).Correct := by
  subst q
  exact h

theorem transport_price (h : S.Priced) : (transport eq S).Priced := by
  subst q
  exact h

theorem transport_projection : HEq (transport eq S).projection S.projection := by
  subst q
  exact HEq.rfl

theorem transport_direct : HEq (transport eq S).direct S.direct := by
  subst q
  exact HEq.rfl

variable (M : Graph.Strategy) (c : Ordinary.Rules) (e : ℕ)
    (A : ∀ d, 5 ≤ d → Ordinary.Exact.Solver c d)
    (hc : ∀ d hd, (A d hd).Correct) (hp : ∀ d hd, (A d hd).Priced)
    (he : M.params = parameters c e M.params.layers M.params.direct)

def attach (pick : TerminalSelector := initialSelector) : Family where
  pick := pick
  rules := c
  operation := e
  layers := M.params.layers
  direct := M.params.direct
  rates := M.rates
  multiplicity := M.multiplicity
  tables := M.tables
  tableCorrect := M.tableCorrect
  tablePrice := M.tablePrice
  solver := A
  solverCorrect := hc
  solverPrice := hp
  rest d hd := transport he (M.services d hd)
  restCorrect d hd := transport_correct he _ (M.serviceCorrect d hd)
  restPrice d hd := transport_price he _ (M.servicePrice d hd)

theorem unchanged (pick : TerminalSelector := initialSelector) :
    let N := (attach M c e A hc hp he pick).strategy
    N.params = M.params ∧ N.rates = M.rates ∧ N.tables = M.tables ∧
      N.multiplicity = M.multiplicity ∧
      ∀ d hd, HEq (N.services d hd).projection (M.services d hd).projection ∧
        HEq (N.services d hd).direct (M.services d hd).direct :=
  ⟨he.symm,rfl,rfl,rfl,fun d hd =>
    ⟨transport_projection he (M.services d hd),transport_direct he (M.services d hd)⟩⟩

end GI.Graph.FirstPlans.Alternative.Promoted
