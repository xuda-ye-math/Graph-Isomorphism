import Isomorphism.First.Quartic.Radical.Visible
import GIMachine.First.Cap.Power

/-!
# Expanding the unary allowance before the labelled call

The exponent is a formula in the degree and the compact action header.
Its power is then evaluated by a fixed RAM loop. Only this expansion
requires an output-sensitive charge before the scheme is compiled.
-/

namespace GI.Quartic.Table.Transitive.Call

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.Formula GI.RAM.First.Sweep GI.Tables

variable (r : Rates)

theorem exponent :
    First.Labels.Transform (fun v : Call r => Codec.nat.put v.B.d ++ v.paired)
      (fun v => v.withCount (height v.j)) := by
  intro α Γ e h
  obtain ⟨hd,h⟩ := First.Labels.readNat h
  have vis := visible e h
  have read : Num Γ (fun i => (e i).j.d) := hd.congr (fun _ => rfl)
  exact (vis.m.add (First.Quartic.width_num read)).put.append h

theorem expand : Active.Run B
    (fun v : Call r => v.withCount (height v.j))
    (fun v => v.withCount (allowance v.j)) (fun _ => []) := by
  refine ⟨0,fun deg _ _ => ⟨.basic First.Cap.power,fun t => 32 * (t+1)^2,
    ⟨32,2,fun _ => le_rfl⟩,?_⟩⟩
  intro v t ht _ s hs
  have run := First.Cap.power_run (height v.j) v.paired (s.set 0 (v.withCount (height v.j)))
    (State.set_here ..) (hs.1 2 (.inl (by decide))) (hs.1 3 (.inl (by decide)))
    (hs.1 4 (.inl (by decide)))
  rw [State.set_set] at run
  have ha : allowance v.j ≤ t := (Nat.le_add_left _ _).trans ht
  exact LocalRun.basic (run.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_right ha _) _)))

private theorem combine {ι : Type} (D : ι → Active.Base) (x y z : ι → Bits)
    (h : First.Labels.Transform (fun i => Codec.nat.put (D i).d ++ x i) y)
    (g : Active.Run D y z (fun _ => [])) :
    Active.Run D x z (fun _ => []) := by
  have pre := (Active.Run.degree D x).before (z := y) h
  exact pre.seq g

theorem power : Active.Run B paired
    (fun v : Call r => v.withCount (allowance v.j)) (fun _ => []) :=
  combine (B (r := r)) paired (fun v => v.withCount (height v.j))
    (fun v => v.withCount (allowance v.j)) (exponent r) (expand r)

end GI.Quartic.Table.Transitive.Call
