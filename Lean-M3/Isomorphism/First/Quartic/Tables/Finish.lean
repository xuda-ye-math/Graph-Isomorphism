import Isomorphism.First.Quartic.Tables.Loop

/-!
# Completing the upper computation

The ordinary intersection engine takes the stack left by the row
sweep. The two traces concatenate in execution order, exactly as for
the bind in the solver on induced actions.
-/

noncomputable section

namespace GI.Quartic.Table.Upper

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Sweep GI.RAM.First.Affine.Upper GI.RAM.Formula GI.Tables

variable {r : Rates} {H : Header r} {deg k n : ℕ} (B : SingleBlock deg k H)
    (hk : deg+19 ≤ k) (j : Lower.Case r) (ρ : j.Action n)
    (hb : j.Gate j.z.base ρ) (c : j.Grid n)
    (hm : n ≤ j.size ^ 4) (hc : SmallCells j.w.p c)
    (s : State) (hs : j.Ready deg s) (h₀ : s.reg 0 = [])

def impose (a : Fin n → Answer j.x.acting) :=
  j.scope.impose (Fixed.Quartic.baseRates r j.d) j.t ((by decide : 1 ≤ 5).trans j.hd) (List.ofFn a)

def finish := impose j ((collect j ρ hb c).run j.g)

set_option maxHeartbeats 500000 in
theorem trace :
    (j.High ρ hb c).run j.g = (finish j ρ hb c).run j.g ∧
    (j.High ρ hb c).requests j.g =
      (collect j ρ hb c).requests j.g ++ (finish j ρ hb c).requests j.g := by
  exact ⟨Query.run_bind j.g (collect j ρ hb c) (impose j),
    Query.requests_bind j.g (collect j ρ hb c) (impose j)⟩

set_option maxHeartbeats 500000 in
include hk hm hs h₀ in
theorem finish_run :
    LocalRun (j.port k) (Intersections.code deg (deg+14))
      (s.set (31+(deg+14)) (answers j ρ hb c))
      (s.set 0 (j.answer ((finish j ρ hb c).run j.g)))
      ((finish j ρ hb c).requests j.g) (Intersections.fee (deg+14) r.operation (cap j.N)) := by
  have hl : (values j ρ hb c).length + 1 ≤ cap j.N := by
    rw [values,List.length_ofFn]
    exact rows j hm
  exact Intersections.run (r := Fixed.Quartic.baseRates r j.d) (b := deg+14) (deg := deg)
    j.g j.hd hk (Nat.lt_add_of_pos_right (by decide)) j.valid s hs.1 h₀ hs.2.1
    j.scope (values j ρ hb c) (compact j ρ hb c) (bits j) (original j) hl

def process := Block.seq (loop (deg+14) B.code) (Intersections.code deg (deg+14))

def processCost (N : ℕ) := 1 + sweepCost B N + Intersections.fee (deg+14) r.operation (cap N)

theorem process_poly : Poly (processCost B) :=
  ((Poly.const 1).add (sweep_poly B)).add
    ((Intersections.fee_poly (deg+14) r.operation).comp cap_poly)

set_option maxHeartbeats 500000 in
include hk hm hc hs h₀ in
theorem process_run :
    let y := batch H j ρ c
    LocalRun (j.port k) (process B) (queued (deg+14) s y.pending y.initial)
      (s.set 0 (j.answer ((j.High ρ hb c).run j.g)))
      ((j.High ρ hb c).requests j.g) (processCost B j.N) := by
  rw [(trace j ρ hb c).1,(trace j ρ hb c).2]
  exact (sweep B j ρ hb c hm hc s hs h₀).seq (finish_run hk j ρ hb c hm s hs h₀)

end GI.Quartic.Table.Upper
