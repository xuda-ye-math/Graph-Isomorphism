import Isomorphism.First.Quartic.Tables.Entries

/-!
# Executing all transitive subproblems

Each restricted orbit inherits the kernel condition and compact input
cells. The loop body preserves both stacks and returns a single compact
wire. The last state has an empty pending stack and one answer per
visited row in reverse order.
-/

namespace GI.Quartic.Table.Upper

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Sweep GI.RAM.First.Affine.Upper GI.Tables

variable {r : Rates} {H : Header r} {deg k n : ℕ} (B : SingleBlock deg k H)
    (j : Lower.Case r) (ρ : j.Action n) (hb : j.Gate j.z.base ρ) (c : j.Grid n)
    (hm : n ≤ j.size ^ 4) (hc : SmallCells j.w.p c)
    (s : State) (hs : j.Ready deg s)

abbrev log (i : Fin n) := (call j ρ hb c i).requests j.g

include hs in
private theorem ready (xs ys : Bits) :
    let u := queued (deg+14) s xs ys
    (localPort (deg+18)).prepared j.d u ∧ u.reg (30+deg) = Orbits.bits j.w j.h j.hf ∧
      u.reg (42+deg) = (adjustInput j.x).reverse := by
  let u := queued (deg+14) s xs ys
  have hr : (localPort (deg+18)).prepared j.d u := by
    refine ⟨fun a ha => ?_,?_⟩
    · rw [show u = _ from rfl,queued_reg _ _ (by omega) (by omega)]
      exact hs.1.1 a (by omega)
    · change u.reg 26 = _
      rw [show u = _ from rfl,queued_reg _ _ (by omega) (by omega)]
      exact hs.1.2
  have ht : u.reg (30+deg) = Orbits.bits j.w j.h j.hf :=
    (queued_reg _ _ (by omega) (by omega) _ _).trans hs.2.1
  have hw : u.reg (42+deg) = (adjustInput j.x).reverse :=
    (queued_reg _ _ (by omega) (by omega) _ _).trans hs.2.2
  exact ⟨hr,ht,hw⟩

set_option maxHeartbeats 450000 in
include hm hc hs in
theorem each (i : Fin n) (xs ys : Bits) :
    let u := queued (deg+14) s xs ys
    LocalRun (j.port k) B.code (u.set 0 ((batch H j ρ c).visit i))
      (u.set 0 (output j ρ hb c i)) (log j ρ hb c i) (B.A * j.N ^ B.b) := by
  let u := queued (deg+14) s xs ys
  obtain ⟨hr,ht,hw⟩ := ready j s hs xs ys
  have h₀ : 1 ≤ (roster j ρ i).points.length := (Label.Orbit.first j.scope ρ i).isLt
  have hn : (roster j ρ i).points.length ≤ n :=
    (Roster.orbit_size ρ j.scope.base.gens j.scope.base.generated i).trans (Fintype.card_fin n).le
  have hv : j.Gate j.z.base (roster j ρ i).action :=
    hb.trans (Label.Orbit.kernel_roster ρ (roster j ρ i))
  have htr := Roster.transitive ρ j.scope.base.gens j.scope.base.generated i ⟨0,h₀⟩
  rw [visit]
  exact B.run j.d j.hd j.w j.h j.hf j.g j.valid j.x j.hx (roster j ρ i).action hv
    (cells j ρ c i) h₀ htr (hn.trans hm)
    (fun a b => hc ((roster j ρ i).atRow a) ((roster j ρ i).atRow b)) u hr ht hw

end GI.Quartic.Table.Upper
