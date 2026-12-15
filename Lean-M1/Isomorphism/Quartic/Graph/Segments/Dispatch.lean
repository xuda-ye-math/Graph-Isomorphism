import Isomorphism.Quartic.Graph.Segments.Interface
import GIMachine.First.Quartic.Segments.Load

/-!
# Dispatch and return for one available job

The suspended continuation includes the unprocessed queue. Putting
it in front of the child's answer appends that answer to the replies
without recoding it or inspecting earlier returns.
-/

namespace GI.Quartic.Table.Lower.Segments

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Affine GI.RAM.First.Sweep GI.RAM.First.Listed GI.Tables

variable {deg k N : ℕ} {r : Rates} {j : Case r} {C : Control.Code} {s : State}
    {I : Block} {finish : Program} (hs : j.Ready deg s)
    (hn : C.next = codeNext deg I finish)

include hs in
theorem held_ready (x v : Bits) :
    let t := held deg s x v
    (localPort (deg+15)).prepared j.d t ∧
    t.reg (30+deg) = Orbits.bits j.w j.h j.hf ∧
    t.reg (42+deg) = (adjustInput j.x).reverse := by
  have hb : j.Ready deg (stored deg s x) := hs.bank _
  refine ⟨⟨fun i hi => ?_,?_⟩,?_,?_⟩
  · rw [held,State.set_other _ (show i ≠ slot deg by unfold slot; omega)]
    exact hb.1.1 i (by omega)
  · change (held deg s x v).reg 26 = _
    rw [held,State.set_other _ (show 26 ≠ slot deg by unfold slot; omega)]
    exact hb.1.2
  · rw [held,State.set_other _ (show 30+deg ≠ slot deg by unfold slot; omega)]
    exact hb.2.1
  rw [held,State.set_other _ (show 42+deg ≠ slot deg by unfold slot; omega)]
  exact hb.2.2

include hs hn in
theorem dispatch {u v z x y : Bits} {qs rs : List (Request j)} {p q : ℕ}
    (hu : u.length ≤ N) (hv : v.length ≤ N) (hx : x.length ≤ 4*N+2)
    (impose : ∀ t, (localPort (deg+15)).prepared j.d t →
      t.reg (30+deg) = Orbits.bits j.w j.h j.hf →
      t.reg (42+deg) = (adjustInput j.x).reverse →
      LocalRun (j.port k) I (t.set 0 u) (t.set 0 z) qs p)
    (child : ∀ t, j.Ready deg t →
      Control.Moves deg C (j.port k) (t.set 0 (v ++ z))
        (t.set 0 (Control.back y)) rs q) :
    Control.Moves deg C (j.port k)
      (s.set 0 (Control.middle (item (some (u,v)) ++ x)))
      (s.set 0 (Control.middle (x ++ y))) (qs ++ rs) (p+q+stepCost N) := by
  have h₁ := hs.1.1 1 (.inl (by decide))
  have h₂ := hs.1.1 2 (.inl (by decide))
  have he := hs.1.1 (slot deg) (.inr (by unfold slot; omega))
  have prep := load_run deg s h₁ h₂ he u v x
  have occupied := held_ready hs x v
  have run := impose (held deg s x v) occupied.1 occupied.2.1 occupied.2.2
  have back := release_run deg s h₂ he x v z
  have h := LocalRun.after prep (run.before back)
  let w := Driver.frame u ++ (Driver.frame v ++ x)
  have h' := Control.split_run (p := beginJob deg I) (q := .basic missing) true w h
  have h'' := Control.split_run (p := Control.split (beginJob deg I) (.basic missing))
    (q := .basic finish) true (true :: w) h'
  unfold codeNext at hn
  rw [← hn] at h''
  have first : Control.Moves deg C (j.port k) _ _ _ _ := Control.middle_run (deg := deg) (c := C) _ h''
  have recStep : Control.Moves deg C (j.port k) _ _ _ _ := child (stored deg s x) (hs.bank _)
  have last : Control.Moves deg C (j.port k) _ _ _ _ := Control.child (x := Control.middle x) (xs := s.reg (Control.stack deg))
    h₁ h₂ recStep
  rw [show Control.bank deg s (s.reg (Control.stack deg)) = s from State.set_id ..] at last
  have both : Control.Moves deg C (j.port k) _ _ _ _ := Segment.append first last
  rw [item,List.cons_append,List.cons_append,List.append_assoc]
  apply Segment.mono both
  simp only [loadCost,Control.middle,Control.tag,List.length_cons,stepCost]
  omega

end GI.Quartic.Table.Lower.Segments
