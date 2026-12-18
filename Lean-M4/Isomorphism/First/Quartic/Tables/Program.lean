import Isomorphism.First.Quartic.Tables.Finish

/-!
# Upper machine from the transitive machine

The same program parses the common header, visits all row orbits and
imposes their answers for every degree. Its polynomial depends only
on the fixed solver and its header bound.
-/

noncomputable section

namespace GI.Quartic.Table.Upper

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Sweep GI.RAM.Formula GI.Tables
open GI.RAM.First.Quartic.Tables (loader)

variable {r : Rates} {H : Header r} {deg k n : ℕ} (B : SingleBlock deg k H)
    (hk : deg+19 ≤ k) (j : Lower.Case r) (ρ : j.Action n)
    (hb : j.Gate j.z.base ρ) (c : j.Grid n)
    (hm : n ≤ j.size ^ 4) (hc : SmallCells j.w.p c)
    (s : State) (hs : j.Ready deg s)

def code := Block.seq (.basic (loader.program (deg+14))) (process B)

def fee (N : ℕ) := 1 + loader.fee (inputCap H N) + processCost B N

theorem polynomial : Poly (fee B) :=
  ((Poly.const 1).add (loader.polynomial.comp (input_poly H))).add (process_poly B)

theorem bound : ∃ A e : ℕ, ∀ N : ℕ, 0 < N → fee B N ≤ A * N^e := by
  obtain ⟨A,e,h⟩ := polynomial B
  refine ⟨A*2^e,e,fun N hn => ?_⟩
  rw [Nat.mul_assoc,← Nat.mul_pow]
  exact (h N).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

include hs in
private theorem cleared : j.Ready deg (s.set 0 []) := by
  refine ⟨⟨fun i hi => ?_,?_⟩,?_,?_⟩
  · rw [State.set_other _ (show i ≠ 0 by omega)]
    exact hs.1.1 i hi
  · change (s.set 0 []).reg 26 = _
    rw [State.set_other _ (by decide)]
    exact hs.1.2
  · rw [State.set_other _ (by omega)]
    exact hs.2.1
  rw [State.set_other _ (by omega)]
  exact hs.2.2

set_option maxHeartbeats 500000 in
include hk hm hc hs in
theorem run :
    LocalRun (j.port k) (code B) (s.set 0 (H.input j.hd j.x ρ c))
      (s.set 0 (j.answer ((j.High ρ hb c).run j.g)))
      ((j.High ρ hb c).requests j.g) (fee B j.N) := by
  have hs' := cleared j s hs
  have init := loader.run (deg+14) (s.set 0 []) (State.set_here ..)
    (hs'.1.1 1 (.inl (by decide))) (fun i hi => hs'.1.1 i (.inr hi))
    (batch H j ρ c) (inputCap H j.N) (input H j ρ c hm hc)
  have result := LocalRun.after init
    (process_run B hk j ρ hb c hm hc (s.set 0 []) hs' (State.set_here ..))
  rw [State.set_set,State.set_set] at result
  exact result

set_option maxHeartbeats 500000 in
def build (hk : deg+19 ≤ k) : UpperBlock deg k H where
  code := code B
  A := (bound B).choose
  b := (bound B).choose_spec.choose
  run := by
    intro d hd w h hf g hg x hx z n ρ hb c _ hm hc D s hs ht hw
    let j : Lower.Case r := ⟨d,hd,w,h,hf,x,hx,g,hg⟩
    exact (run B hk j ρ hb c hm hc s ⟨hs,ht,hw⟩).mono
      ((bound B).choose_spec.choose_spec j.N j.nonzero)

end GI.Quartic.Table.Upper
