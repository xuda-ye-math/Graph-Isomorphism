import GITheory.Bound.Enumeration.Scale
import Isomorphism.First.Quartic.Ordinary.Regular.Visible.Engine
import Isomorphism.First.Quartic.Ordinary.Layers.Compose
import Isomorphism.First.Quartic.Projection.Cap
import GIReduce.Bound.Ordinary.Enlarge.QuarticTop.Scale

/-!
# The stopping test on an ordinary callback

A visible upper packet starts with the root measure. The stopping
slice is computed on its own ordinary presentation. The degree
allowance for this computation is recovered by two integer logarithms
and a power capped at the enumeration scale.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful

open GI.Faithful.Ordinary GI.Quartic.OrdinaryRAM
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Engine
open GI.RAM.Quartic.Aligned.Common

namespace Callback

variable {α β : Type} {Γ : Context α} {x : α → Gate.Input}

theorem scale {d : α → ℕ} (hd : ∀ i, 5 ≤ d i) (degree : Num Γ d)
    (work : Num Γ (fun i => GI.Enumeration.workScale (d i))) :
    Num Γ (fun i => (Scales.mk (d i)).F) := by
  have hl := (Num.const Γ 1).add (QuarticProjection.floorLog
    ((Num.const Γ 1).add (QuarticProjection.floorLog (degree.add (Num.const Γ 4)))))
  exact (Cap.capped work (degree.mul hl)).congr (fun i => min_eq_right (GI.Enumeration.old_work_le (hd i)))

structure Known (Γ : Context α) (x : α → Gate.Input) : Prop where
  degree : Num Γ (fun i => (x i).x.d)
  work : Num Γ (fun i => GI.Enumeration.workScale (x i).x.d)
  packet : Word Γ (fun i => (x i).word)

namespace Known

variable (h : Known Γ x)
include h

theorem reindex (e : β → α) : Known (Γ.reindex e) (fun i => x (e i)) :=
  ⟨h.degree.reindex e,h.work.reindex e,h.packet.reindex e⟩

theorem engine : Engine.Given Γ (fun i => (x i).x) := by
  have hw := Gate.body h.packet
  unfold GI.Quartic.Large.shortWord FrameTable.Promotion.wrap at hw
  have hp : Word Γ (fun i => (x i).x.j.payload.encode) :=
    (Fields.split (Fields.split hw).2).2
  have hs := single_packet (x := fun i => (x i).x) hp
  have hn : Num Γ (fun i => (x i).x.t.measure) := (Num.const _ 16).add hs.length
  have hf := scale (fun i => (x i).x.hd) h.degree h.work
  exact ⟨h.degree,hp,hf,hf.mul (Cap.fixed_power hn 26)⟩

theorem target : At Γ (fun i => (x i).x) (fun i => (x i).F.goal (x i).x.hd) :=
  Slices.ordinary_goal_all h.engine (F := fun i => (x i).F) (Gate.body h.packet)

variable (W : Traversal)
include W

theorem reached : Num Γ (fun i => bit ((x i).F.Reached (x i).x.hd)) :=
  Gate.reaches W h.engine h.target

theorem question :
    Word Γ (fun i => false :: ShortRead.Second.question (x i).size
      ((x i).F.question (x i).x.hd).pureTop) := by
  have hv := Slices.question h.engine (fun i => (x i).F) (Gate.last W h.engine h.target)
  have hq := Gate.remove (m := fun i => (x i).x.j.measure)
    (v := fun i => ((x i).F.question (x i).x.hd).pureTop.encode) hv
  have hm := Gate.measure (m := fun i => (x i).size) (v := fun i => visiblePacket (x i).F)
    h.packet
  exact (Word.bit Γ false).append (hm.put.append hq)

end Known
end Callback
end GI.Quartic.Large.Linear.Jobs.ChartRAM


