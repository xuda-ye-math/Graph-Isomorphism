import Isomorphism.Quartic.Graph.Lower.Parse
import Isomorphism.Quartic.Graph.Lower.Run
import Isomorphism.First.Quartic.Radical.Program

/-!
# Starting the lower loop from the prepared packet

Read the recorded endpoints, prepend the trivial endpoint and retain
the adjusted table. The controller goes straight to the upper routine
if there is no strict step. All fields are computed from the input.
-/

noncomputable section

namespace GI.Quartic.Table.Lower

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Affine
open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.Tables GI.Tables.Fixed

namespace Case

variable {r : Rates} (j : Case r)

abbrev request := Layers.Quartic.request j.hd j.x

theorem series_path {U : Node j.image} (p : Fixed.Quartic.Interval j.image U) :
    First.Quartic.series p = (Codec.permutation j.image.b).list.list.put (j.path p) := by
  cases p <;> rfl

variable {α : Type} {Γ : Context α} (y : α → Case r)

theorem reserve_num (hw : Word Γ (fun i => (y i).initial))
    (table : Word Γ (fun i => adjustOutput (y i).x)) :
    Num Γ (fun i => (y i).N) := by
  have h₀ : Num Γ (fun i => requestScale (y i).d) :=
    hw.headField.congr (fun _ => field_zero _ _)
  have h₁ : Num Γ (fun i => (y i).d) :=
    (hw.field (Num.const _ 1)).congr
      (fun _ => by rw [initial, Layers.Quartic.prepared, field_succ, field_zero])
  have h₂ : Num Γ (fun i => (y i).t.measure (y i).R) :=
    (hw.field (Num.const _ 2)).congr
      (fun _ => by rw [initial, Layers.Quartic.prepared, field_succ, field_succ, field_zero])
  apply ((((h₀.add (h₂.sub (Num.const _ 16))).add h₁).add table.length).add (Num.const _ 2)).congr
  intro i
  rw [Tables.Input.measure, Nat.add_sub_cancel_left]
  rfl

theorem prepend_bottom {l : ∀ i, (y i).Path}
    (hw : Word Γ (fun i => (Codec.permutation (y i).image.b).list.list.put (l i))) :
    Word Γ (fun i => (y i).endpoints (Node.bot (y i).image) (l i)) := by
  have count : Num Γ (fun i => (l i).length) :=
    hw.headField.congr (fun _ => field_zero _ _)
  have data : Word Γ (fun i => (l i).flatMap (Codec.permutation (y i).image.b).list.put) :=
    (hw.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)
  apply ((count.add (Num.const _ 1)).put.append ((Word.bit _ false).append data)).congr
  intro i
  rfl

theorem entry_word (hw : Word Γ (fun i => (y i).initial)) :
    Word Γ (fun i => (y i).start (Layers.Quartic.headerSpec r)) := by
  let f := fun i => (y i).request
  obtain ⟨size, rest⟩ := First.Quartic.Request.after_header r f hw
  obtain ⟨prof, table⟩ := First.Quartic.Request.suffix r f hw
  have series : Word Γ (fun i => First.Quartic.series (y i).prepared.path) :=
    (Restrict.before_word rest (prof.append table)).congr (fun _ => Restrict.before_append _ _)
  have hdr : Word Γ (fun i => (Layers.Quartic.headerSpec r).framed (y i).hd (y i).x) :=
    Layers.Quartic.framed_word r (fun i => (y i).hd) (fun i => (y i).x) hw
  apply payload_word (B := fun i => Node.bot (y i).image)
    (xs := fun i => (y i).path (y i).prepared.path)
    (ρ := fun i => (y i).x.action) (c := fun i => (y i).x.restricted)
    hdr (reserve_num y hw table) size _ table table
  exact prepend_bottom y (series.congr fun i => (y i).series_path _)

def entry (r : Rates) : Level.Routine (@initial r) (fun j => j.start (Layers.Quartic.headerSpec r)) :=
  Level.compile (entry_word id (Restrict.input _))

theorem entry_run (deg : ℕ) (s : State) (hs : (localPort (deg + 13)).prepared j.d s) :
    RunsTo ((entry r).code (deg + 13)) (s.set 0 j.initial)
      (s.set 0 (j.start (Layers.Quartic.headerSpec r)))
      ((entry r).A * (j.initial.length + 1) ^ (entry r).b) := by
  have hh : high (deg + 13) (s.set 0 j.initial) := fun i hi => by
    rw [State.set_other _ (show i ≠ 0 by omega)]
    exact hs.1 i (.inr hi)
  have h := (entry r).run _ j _ hh (State.set_here ..)
  rwa [State.set_set] at h

end Case

end GI.Quartic.Table.Lower
