import GIReduce.Table.Fibers.Payload

/-!
# Choosing the elementary or the structural string solver

The elementary solver is exact without any services. Its sufficient cost
test examines the original orbits and their colors. An unsuccessful test
sends the complete compatible table through T2. Either route returns
generators of the full stabilizer on the original paired domains.
-/

namespace GI.Graph.Payload

open GI.Faithful GI.Tables GI.Bound

variable {p : Parameters} {r : Rates} {d : ℕ} (w : Payload) (h : GammaHat d w.baseGroup)
    (T : Reduction r d) (S : Services p d)

/-- One orbit and color scan per row covers the preliminary test.
The charge per scan is permitted a fixed polynomial in the input length. -/
def guardCost (e : ℕ) := (w.x + 1) * w.size ^ e

def solveString : List (PermPair w.p w.x) × ℕ :=
  let a := if w.Eligible d then w.byFibers r.operation else w.viaTables h T S
  (a.1, w.guardCost r.operation + a.2)

theorem solveString_easy (he : w.Eligible d) :
    w.solveString h T S =
      ((w.byFibers r.operation).1, w.guardCost r.operation + (w.byFibers r.operation).2) := by
  simp only [solveString, ite_eq_left he]

theorem solveString_exact (ht : T.Correct) (hc : S.Correct) :
    listGroup (w.solveString h T S).1 = w.answer := by
  unfold solveString
  split
  · exact w.byFibers_exact _
  · exact w.viaTables_exact h T S ht hc

theorem solveString_length (ht : T.Correct) (hc : S.Correct) :
    (w.solveString h T S).1.length ≤ (w.p + w.x) ^ 2 := by
  unfold solveString
  split
  · exact w.byFibers_length _
  · exact w.viaTables_length h T S ht hc

def stringWork (p : Parameters) (r : Rates) : Monomial :=
  Monomial.plus ⟨0, r.operation + 1⟩
    ((fiberWork r.operation).plus (r.viaWork p))

theorem solveString_cost (hd : 5 ≤ d) (ht : T.Priced) (hc : S.Correct) (hp : S.Priced) :
    (w.solveString h T S).2 ≤ (stringWork p r).eval (Scales.mk d).F w.size := by
  let sc := Scales.mk d
  have hn := w.size_inputs
  have hw : 2 ≤ w.size := by omega
  apply le_trans _ (Monomial.plus_eval _ _ sc.F_pos hw)
  apply Nat.add_le_add
  · change (w.x + 1) * w.size ^ r.operation ≤ sc.F ^ 0 * w.size ^ (r.operation + 1)
    rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  apply le_trans _ (Monomial.plus_eval _ _ sc.F_pos hw)
  split
  · exact le_trans (w.byFibers_cost _ ‹_›) (Nat.le_add_right _ _)
  · exact le_trans (w.viaTables_cost h T S hd ht hc hp) (Nat.le_add_left _ _)

theorem solveString_budget (hd : 5 ≤ d) (ht : T.Priced) (hc : S.Correct) (hp : S.Priced) :
    (w.solveString h T S).2 ≤
      Budget 1 (stringWork p r).param (4 * (stringWork p r).size) w.encode.length d :=
  w.to_budget (w.solveString_cost h T S hd ht hc hp)

end GI.Graph.Payload

namespace GI

open GI.Faithful GI.Tables

/-- A uniform family of paired-payload solvers for the graph layer.
The constants are independent of the input and of the degree bound. -/
theorem payload_of_tables (p : Parameters) (r : Rates)
    (tables : ∀ d, 5 ≤ d → Reduction r d) (services : ∀ d, 5 ≤ d → Services p d)
    (tables_ok : ∀ d hd, (tables d hd).Correct)
    (tables_cost : ∀ d hd, (tables d hd).Priced)
    (correct : ∀ d hd, (services d hd).Correct)
    (priced : ∀ d hd, (services d hd).Priced) :
    ∃ a b : ℕ, ∀ (d : ℕ) (hd : 5 ≤ d) (w : Graph.Payload)
      (h : GammaHat d (listGroup w.body.1)),
      let z := w.solveString h (tables d hd) (services d hd)
      listGroup z.1 = w.answer ∧ z.1.length ≤ (w.p + w.x) ^ 2 ∧
        z.2 ≤ Budget 1 a b w.encode.length d := by
  let q := Graph.Payload.stringWork p r
  refine ⟨q.param, 4 * q.size, ?_⟩
  intro d hd w h
  exact ⟨w.solveString_exact h _ _ (tables_ok d hd) (correct d hd),
    w.solveString_length h _ _ (tables_ok d hd) (correct d hd),
    w.solveString_budget h _ _ hd (tables_cost d hd) (correct d hd) (priced d hd)⟩

/-- The graph's abstract reply interface is mathematical and does not
incorporate a charge. Use the preceding theorem for the numerical bound. -/
def payloadSolverOfTables {p : Parameters} {r : Rates} {d : ℕ}
    (T : Reduction r d) (S : Services p d) (ht : T.Correct) (hc : S.Correct) :
    Graph.PayloadSolver d :=
  fun w h => asGenerators w.answer _ (w.solveString_exact h T S ht hc)

/-- This version makes no promise concerning the running time. -/
def payloadSolverByFibers (e d : ℕ) : Graph.PayloadSolver d :=
  fun w _ => asGenerators w.answer _ (w.byFibers_exact e)

end GI
