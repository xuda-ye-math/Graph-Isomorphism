import Isomorphism.Quartic.Graph.Lower.Round
import Isomorphism.Quartic.Graph.Segments.Interface

/-!
# One active trial

The imposed constraints produce the grid for a recursive call on the
conjugation action. The order of the two request lists is fixed. The
first charge on the grid pays for one extra unit in the child's bound.
-/

namespace GI.Quartic.Table.Lower.Round

open GI.RAM GI.RAM.First.Affine GI.Tables GI.Tables.Fixed
open GI.RAM.First.Quartic.LowerOps (conditions)

variable {r : Rates} (a : Round r)
    (b : a.Parent) (u : a.j.x.acting) (i : a.Index)

abbrev target := OrbitLayer.target a.z.L u i

def terms := conditions a.z b (a.target u i)

def impose := ImposeBlock.call a.j (a.terms b u i)

def table := (a.impose b u i).run a.j.g

def child := a.D a.z.conj a.conj_kernel (a.table b u i)

def prepFee :=
  a.z.reps.length ^ 2 * OrbitLayer.prepareUnits a.n a.z.reps.length a.j.w.p *
    a.j.size ^ a.j.Inner.operation

theorem trial_eq : a.trial b u i =
    (Query.charge a.prepFee (a.impose b u i)).bind fun grid =>
      (a.D a.z.conj a.conj_kernel grid).bind fun z => .done (shift (a.target u i) z) := rfl

theorem triple (p q : a.Index) : (a.terms b u i p q).length = 3 := rfl

theorem small_terms (p q : a.Index) : ∀ z ∈ a.terms b u i p q, Compact a.j.w.p z := by
  let _ := a.z.A.membership a.j.scope
  exact a.z.p.constraints_compact a.j.scope a.z.L b a.c (a.target u i) a.compact p q

theorem small_table : SmallCells a.j.w.p (a.table b u i) :=
  matrix_compact _ _ (fun _ _ => a.j.scope.impose_compact _ _ _ _ _)

theorem small_child : Compact a.j.w.p ((a.child b u i).run a.j.g) :=
  a.short _ _ _

theorem trial_run : (a.trial b u i).run a.j.g =
    shift (a.target u i) ((a.child b u i).run a.j.g) := by
  rw [trial_eq, Query.run_bind, Query.run, Query.run_bind, Query.run]
  rfl

theorem trial_log : (a.trial b u i).requests a.j.g =
    (a.impose b u i).requests a.j.g ++ (a.child b u i).requests a.j.g := by
  rw [trial_eq, Query.requests_bind, Query.requests, Query.run, Query.requests_bind,
    Query.requests, List.append_nil]
  rfl

theorem trial_fee : (a.child b u i).localCost a.j.g + 1 ≤
    (a.trial b u i).localCost a.j.g := by
  have hl : 0 < a.z.reps.length := a.z.L.positive
  have hN : 0 < a.j.size := lt_of_lt_of_le (by decide) (a.j.t.min_measure a.j.extended)
  have hpos : 1 ≤ a.prepFee :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hl)
      (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))) (Nat.pow_pos hN)
  rw [trial_eq, Query.localCost_bind, Query.localCost, Query.run, Query.localCost_bind,
    Query.localCost, Nat.add_zero, Nat.add_comm _ 1]
  exact Nat.add_le_add_right (hpos.trans (Nat.le_add_right _ _)) _

end GI.Quartic.Table.Lower.Round
