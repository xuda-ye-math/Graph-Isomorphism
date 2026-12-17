import Isomorphism.First.Quartic.Impose.Raw
import Isomorphism.First.Quartic.Impose.Size

/-!
# Recovering the calls of the enlarged presentation

Run the original table program on all cell conjunctions and transport
its entire trace to the padded table. The same block and fee function
work for every admissible degree.
-/

noncomputable section

namespace GI.Quartic.Table.Lower.ImposeBlock

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Sweep GI.RAM.First.Quartic.Impose GI.RAM.Formula GI.Tables
open GI.Quartic.Table.Intersections

variable {deg k : ℕ} {r : Rates} (hk : deg+25 ≤ k)

def loopCode (r : Rates) (hk : deg+25 ≤ k) : Block :=
  ListedBlock.core First.Seed.solver (Orbits.Meet.build (deg+20) k r hk)

def loopCost (r : Rates) (hk : deg+25 ≤ k) (N : ℕ) :=
  ListedBlock.coreFee First.Seed.solver (Orbits.Meet.build (deg+20) k r hk) (quota r N)

theorem loop_poly (r : Rates) : Poly (loopCost r hk) :=
  (Poly.const _).mul (First.Stage.power (quota_poly r) _)

variable (j : Case r) {m : ℕ} (cs : Fin m → Fin m → List (Answer j.x.acting))
    (hn : m ≤ j.size ^ 4) (hl : ∀ a b, (cs a b).length = 3)
    (hc : ∀ a b, ∀ z ∈ cs a b, Compact j.w.p z)

include hn hl hc in
theorem engine (s : State) (hs : (localPort (deg + 15)).prepared j.d s)
    (ht : s.reg (30+deg) = Orbits.bits j.w j.h j.hf) :
    let D := call j cs
    let x := sheet j (D.run j.g)
    LocalRun (j.port k) (loopCode r hk) (s.set 0 (request j cs).output)
      (s.set 0 x.input) (D.requests j.g) (loopCost r hk j.N) ∧
      x.input.length ≤ finalSize (quota r j.N) := by
  let u := s.set 0 []
  have hu : (localPort (deg+15)).prepared j.d u := by
    refine ⟨fun i hi => ?_,?_⟩
    · rw [show u = _ from rfl,State.set_other _ (show i ≠ 0 by omega)]
      exact hs.1 i hi
    change u.reg 26 = _
    rw [show u = _ from rfl,State.set_other _ (by decide)]
    exact hs.2
  have hb : u.reg (30+deg) = Orbits.bits j.w j.h j.hf :=
    (State.set_other _ (by omega) _).trans ht
  have hr : m ≤ (Layer.pairs m).length := by
    rw [Layer.pairs_length]
    exact Nat.le_self_pow (by decide) _
  let B := Orbits.Meet.build (deg+20) k j.Inner hk
  have h := raw First.Seed.solver B hu (State.set_here ..) j.hd
    (replies j.g) (good j.g j.valid) (select j cs) (Layer.pairs m) hr hb
    (fun i _ => j.scope.operands_compact _ (hc i.1 i.2)) (base_bits j) (visits j hn)
    (fun i _ => (operands j cs hl i).trans (room r _)) (fun i _ => charged j cs hl hc i)
  have run := relay j.g _ _ _ _ _ h.1
  rw [← request_output j cs,← sheet_input j cs,log_eq j cs,show u = _ from rfl,State.set_set,State.set_set] at run
  refine ⟨run,sheet_bound j hn _ ?_⟩
  rw [sheet_flat]
  exact h.2

end GI.Quartic.Table.Lower.ImposeBlock
