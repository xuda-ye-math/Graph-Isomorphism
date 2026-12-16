import Isomorphism.First.Quartic.Radical.Header
import GIMachine.First.Quartic.Radical.Compiler
import Isomorphism.Quartic.Graph.Lower.Upper

/-!
# A listed header for every adjusted residual

The textual representation of the paired action is computed from the
adjusted table. Its generator order agrees with the projected action
on the original residual scope.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Quartic

open GI.RAM GI.RAM.Formula GI.Tables GI.Tables.Fixed.Quartic
open GI.Faithful (Numbered)

variable {G : Type} [Group G] {d p : ℕ}
    {R : Numbered d p G} {t : Tables.Input G}
    (r : Rates) (hd : 5 ≤ d) (x : Tables.Residual R t 10)

private theorem raw_columns {H : Type} [Group H] {n : ℕ}
    (gs : List H) (a : H →* Faithful.Perm p) (f : H →* Faithful.Perm n) :
    ((gs.map (a.prod f.rangeRestrict)).map (fun g => (g.1,g.2.val))) =
      gs.map (a.prod f) := by
  rw [List.map_map]
  rfl

private theorem remap {H K : Type} [Group H] [Group K] {n : ℕ}
    (gs : List H) (a : H →* Faithful.Perm p) (f : H →* K)
    (ρ : RightAction K (Fin n)) (u : ℕ) :
    ((gs.map (a.prod f)).map (fun g => (g.1,(Copies.points ρ u).toPerm g.2))) =
      gs.map (a.prod (Copies.points (ρ.comap f) u).toPerm) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro g _
  apply congrArg (fun y => (a g,y))
  apply Equiv.ext
  intro j
  change Label.Columns.tag (Label.Columns.column j) (ρ.act (Label.Columns.point j) (f g)⁻¹) =
    Label.Columns.tag (Label.Columns.column j) (ρ.act (Label.Columns.point j) (f g⁻¹))
  rw [map_inv]

def job : First.Quartic.Labels.Job where
  y := request hd x
  p := p
  gens := x.scope.base.gens.map (x.scope.base.action.prod (Fixed.task x).projection.project)
  first := rfl
  columns := congrArg (Packet.columnCodec p x.degree).list.put
    (raw_columns x.scope.base.gens x.scope.base.action x.action.toPerm)

private theorem labels {H K : Type} [Group H] [Group K]
    (gs : List H) (a : H →* Faithful.Perm p) (f : H →* K)
    (M : Label.Marking K) (u : ℕ) :
    let n := (u + 1) * M.n
    let wrap := fun l => Codec.nat.put p ++ (Codec.nat.put n ++ (Codec.nat.put M.m ++
      ((Codec.nat.vector n).put (fun i => (M.layer.parent (Label.Columns.point i)).val) ++
       (Packet.columnCodec p n).list.put l)))
    wrap ((gs.map (a.prod f)).map (fun g => (g.1,(Copies.points M.points u).toPerm g.2))) =
      wrap (gs.map (a.prod (Copies.points (M.points.comap f) u).toPerm)) := by
  intro n wrap
  exact congrArg wrap (remap gs a f M.points u)

set_option maxHeartbeats 900000 in
theorem job_header :
    (job hd x).header r = header r hd x := by
  dsimp only [First.Quartic.Labels.Job.header,First.Quartic.Labels.Job.count,
    First.Quartic.Labels.Job.marks,First.Quartic.Labels.Job.radical,
    First.Quartic.Labels.Job.pairs,First.Quartic.Labels.Job.row,job,request,header,marks,points]
  have hh := labels (K := ↥(Fixed.task x).image.P) x.scope.base.gens x.scope.base.action
    (Fixed.task x).projection.project (marks r hd x) (Fixed.Quartic.width d)
  dsimp only [marks] at hh
  exact hh

theorem header_length :
    (header r hd x).length ≤ First.Quartic.Labels.factor r *
      (reserve x) ^ First.Quartic.Labels.power r := by
  rw [← job_header]
  exact First.Quartic.Labels.length r (job hd x)

def headerSpec : GI.Quartic.Table.Header r where
  word hd x := header r hd x
  A := First.Quartic.Labels.factor r
  b := First.Quartic.Labels.power r
  length hd x _ := header_length r hd x

theorem header_run (k : ℕ) (s : State) (hs : First.high k s)
    (hw : s.reg 0 = prepared x r) :
    RunsTo (First.Quartic.Labels.program r k) s (s.set 0 (header r hd x))
      ((First.Quartic.Labels.build r).A * ((prepared x r).length + 1) ^
        (First.Quartic.Labels.build r).b) := by
  rw [← job_header]
  exact (First.Quartic.Labels.build r).run k (job hd x) s hs hw

section Formula

variable {α : Type} {Γ : Context α} {G : α → Type} [∀ i, Group (G i)] {d p : α → ℕ}
    {R : ∀ i, Numbered (d i) (p i) (G i)} {t : ∀ i, Tables.Input (G i)}
    (hd : ∀ i, 5 ≤ d i) (x : ∀ i, Tables.Residual (R i) (t i) 10)

theorem header_word (h : Word Γ (fun i => prepared (x i) r)) :
    Word Γ (fun i => header r (hd i) (x i)) :=
  (First.Quartic.Labels.header r (fun i => job (hd i) (x i)) h).congr
    (fun i => job_header r (hd i) (x i))

theorem framed_word (h : Word Γ (fun i => prepared (x i) r)) :
    Word Γ (fun i => framed r (hd i) (x i)) := by
  have hw := header_word r hd x h
  exact hw.length.put.append hw

end Formula

end GI.Graph.FirstPlans.Frame.Layers.Quartic
