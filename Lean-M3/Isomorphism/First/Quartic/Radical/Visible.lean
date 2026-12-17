import Isomorphism.First.Quartic.Radical.Call
import GIMachine.First.Quartic.Tables.Extended

/-!
# Recovering visible data from a transitive input

The external table and the row table remain independent. The first
yields the enlarged logical measure and the ambient generators. The
second gives the current scope and its action on the rows.
-/

namespace GI.Quartic.Table.Transitive.Call

open GI.RAM GI.RAM.Formula GI.RAM.First.Quartic
open GI.Tables GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers

variable {r : Rates} {α : Type} {Γ : Context α} (e : α → Call r)

structure Visible (Γ : Context α) (e : α → Call r) : Prop where
  ambient : Word Γ (fun i => ((e i).j.t.packet (e i).j.R).encode)
  header : Word Γ (fun i => Transitive.raw (e i).R (e i).P)
  rows : Word Γ (fun i => (Transitive.square (e i).R (e i).τ (e i).c).encode)

private theorem presentation {G H : Type} [Group G] [Group H] {d p : ℕ}
    {R : Faithful.Numbered d p G} (t : GI.Tables.Input G) (S : Fixed.Scope R H) :
    (Fixed.Power.scope S t 13).base = S.base := rfl

private theorem encoded (v : Call r) : v.input =
    First.Labels.pair (Transitive.raw v.R v.P) (Transitive.square v.R v.τ v.c).encode := by
  have eq : v.R = v.j.x.scope.base := presentation v.j.t v.j.x.scope
  rw [eq]
  simp only [input,Header.input,Header.framed,Layers.Quartic.headerSpec,Layers.Quartic.header,
    First.Labels.pair,First.Labels.frame,Transitive.square,packet,columns,
    Transitive.raw,Restriction.parents,Restriction.columns,P,Layers.Quartic.layer,
    Fixed.Quartic.Labels.layer,Fixed.Quartic.Copies.layer,Layer.comap,Layers.Quartic.marks,
    Layers.Quartic.points]

theorem visible (h : Word Γ (fun i => (e i).paired)) : Visible Γ e := by
  unfold paired at h
  have a := First.Labels.readPair h
  have b : Word Γ (fun i => First.Labels.pair (Transitive.raw (e i).R (e i).P)
      (Transitive.square (e i).R (e i).τ (e i).c).encode) := a.2.congr (fun i => encoded (e i))
  exact ⟨a.1,(First.Labels.readPair b).1,(First.Labels.readPair b).2⟩

namespace Visible

variable {e} (h : Visible Γ e)

include h

theorem p : Num Γ (fun i => (e i).j.w.p) := First.Restrict.degree_num h.ambient
theorem k : Num Γ (fun i => (e i).k) := First.Restrict.rows_num h.rows

theorem size : Num Γ (fun i => (e i).j.size) :=
  Transitive.measure (fun i => (e i).j.R) (fun i => (e i).j.t) h.ambient

theorem n : Num Γ (fun i => (e i).n) := by
  have a := h.header
  unfold Transitive.raw at a
  exact (First.Labels.readNat (First.Labels.readNat a).2).1

theorem m : Num Γ (fun i => (e i).m) := by
  have a := h.header
  unfold Transitive.raw at a
  exact (First.Labels.readNat (First.Labels.readNat (First.Labels.readNat a).2).2).1

theorem ambient_generators : First.Image.PermList Γ
    (fun i => (e i).j.R.gens.map (e i).j.R.action) := by
  have c : First.Scan.Batch Γ (fun i =>
      (e i).j.R.gens.map ((e i).j.R.action.prod (e i).j.t.action.toPerm)) :=
    First.Restrict.columns_word h.ambient
  exact Transitive.generators (fun i => (e i).j.R) (fun i => (e i).j.t.action)
    h.p (First.Restrict.rows_num h.ambient) c

theorem row_generators : First.Image.PermList Γ
    (fun i => (e i).R.gens.map (e i).R.action) := by
  have c := First.Restrict.columns_word h.rows
  simp only [First.Restrict.columns,Transitive.square] at c
  exact Transitive.generators (fun i => (e i).R) (fun i => (e i).τ) h.p h.k c

theorem domain : Word Γ (fun i => (e i).D.header) := by
  simp only [D,Active.Domain.header,Active.Base.header,B]
  have out := (h.p.put.append h.ambient_generators).append h.row_generators
  exact out

theorem shared : Word Γ (fun i => Restriction.shared (e i).R (e i).P) :=
  (Transitive.shared (fun i => (e i).R) (fun i => (e i).P) h.header).2

theorem rect : Word Γ (fun i => Restriction.rect (e i).R (e i).side (e i).side (e i).c) :=
  Transitive.rect (fun i => (e i).j.scope) (fun i => (e i).τ) (fun i => (e i).start)
    (fun i => (e i).c) (fun i => (e i).transitive) (Num.const _ 0) h.rows

theorem names : Word Γ (fun i => Restriction.names (e i).R (e i).z) :=
  Transitive.names (fun i => (e i).j.scope) (fun i => (e i).τ) (fun i => (e i).start)
    (fun i => (e i).c) (fun i => (e i).transitive) (Num.const _ 0) h.rows
    (fun i => (e i).ρ) (fun i => (e i).hb)

end Visible

end GI.Quartic.Table.Transitive.Call
