import Isomorphism.First.Quartic.Tables.Sweep

/-!
# Traversing the ordered queue

An orbit solver is invoked once per row. In particular, several visits
to the same orbit produce the same repetitions in the physical trace
as in the mathematical computation.
-/

noncomputable section

namespace GI.Quartic.Table.Upper

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Sweep GI.RAM.First.Affine.Upper GI.RAM.Formula GI.Tables
open GI.RAM.First.Quartic.Tables (loader)

variable {r : Rates} {H : Header r} {deg k n : ℕ} (B : SingleBlock deg k H)
    (j : Lower.Case r) (ρ : j.Action n) (hb : j.Gate j.z.base ρ) (c : j.Grid n)
    (hm : n ≤ j.size ^ 4) (hc : SmallCells j.w.p c)
    (s : State) (hs : j.Ready deg s) (h₀ : s.reg 0 = [])

def item (H : Header r) (N : ℕ) := loader.fee (inputCap H N) + (cap N)^7

def sweepCost (N : ℕ) := sweepFee (B.A * N^B.b) (item H N) (cap N)

theorem sweep_poly : Poly (sweepCost B) := by
  have per : Poly (item H) :=
    (loader.polynomial.comp (input_poly H)).add (First.Stage.power cap_poly 7)
  have body := (Poly.const B.A).mul (First.Stage.power Poly.input B.b)
  exact (((body.add ((Poly.const 33).mul per)).add (Poly.const 30)).mul cap_poly).add (Poly.const 1)

include hs in
private theorem drained (ys : Bits) :
    queued (deg+14) s [] ys = s.set (31+(deg+14)) ys := by
  apply State.set_eq
  rw [State.set_other _ (show 32+(deg+14) ≠ 31+(deg+14) by omega)]
  exact hs.1.1 _ (.inr (by omega))

def answers := frames (First.Listed.wire j.scope.base) (values j ρ hb c).reverse ++
  Driver.frame (First.Listed.wire j.scope.base (Orbit.start j.scope.base))

include hm hc hs h₀ in
theorem sweep :
    let y := batch H j ρ c
    LocalRun (j.port k) (loop (deg+14) B.code)
      (queued (deg+14) s y.pending y.initial)
      (s.set (31+(deg+14)) (answers j ρ hb c))
      ((collect j ρ hb c).requests j.g) (sweepCost B j.N) := by
  have bounds (i : Fin n) :
      ((batch H j ρ c).visit i).length ≤ item H j.N ∧
      (output j ρ hb c i).length ≤ item H j.N :=
    ⟨(loader.visit (batch H j ρ c) (inputCap H j.N) (input H j ρ c hm hc) i).trans (Nat.le_add_right _ _),
      (output_length j ρ hb c i).trans (Nat.le_add_left _ _)⟩
  have run := loop_run (deg+14) B.code (I := Fin n) (P := j.port k)
    (fun i => (batch H j ρ c).visit i) (output j ρ hb c) (log j ρ hb c)
    (item H j.N) (B.A * j.N^B.b) s h₀ (hs.1.1 1 (.inl (by decide)))
    (each B j ρ hb c hm hc s hs) bounds (List.finRange n) (batch H j ρ c).initial
  rw [drained j s hs,stack,List.length_finRange] at run
  have logs : (collect j ρ hb c).requests j.g = (List.finRange n).flatMap (log j ρ hb c) :=
    Collect.requests _ _ _ _
  rw [logs]
  exact run.mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ ((Nat.le_succ n).trans
    (rows j hm))) _)

end GI.Quartic.Table.Upper
