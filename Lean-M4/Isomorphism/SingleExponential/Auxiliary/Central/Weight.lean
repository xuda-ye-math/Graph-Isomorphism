import Isomorphism.SingleExponential.Auxiliary.Central.Gates

/-!
# Reading one matrix of all cut transitions

First test whether the ordered pair of positions describes an edge.
On the positive branch the edge determines the return element, and
its genuine matrix is repeated on each multiplicity coordinate.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Position.Batches
open Elimination Module ExtensionRows Central

open scoped Kronecker

namespace Family

variable (q : Family) (i : q.I)

abbrev multiple := (q.firstAxis i).product (q.partner i)
abbrev fiber := (q.multiple i).product (q.tensor i)
abbrev main := (q.places i).product (q.axis i)
abbrev extra := (q.pairs i).product (q.fiber i)
abbrev total := (q.main i).sum (q.extra i)
abbrev weight := (q.cuts i).atlas.weight (q.coupling i).m (Fin (q.P.p i) × q.T i)

end Family

namespace Family.Visible

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {q : α → Family}

variable (h : Visible Γ q)
include h

variable (i : ∀ a, (q a).I) (hi : Num Γ (fun a => (q a).rank (i a)))
include hi

theorem axis : Axes.Visible Γ (fun a => (q a).field (i a)) (fun a => (q a).axis (i a)) :=
  (h.firstAxis i hi).product (h.secondAxis i hi)

theorem multiple : Axes.Visible Γ (fun a => (q a).field (i a)) (fun a => (q a).multiple (i a)) :=
  (h.firstAxis i hi).product (h.partner i hi)

theorem fiber : Axes.Visible Γ (fun a => (q a).field (i a)) (fun a => (q a).fiber (i a)) :=
  (h.multiple i hi).product (h.tensor i hi)

theorem main : Axes.Visible Γ (fun a => (q a).field (i a)) (fun a => (q a).main (i a)) :=
  (h.places i hi).product (h.axis i hi)

theorem extra : Axes.Visible Γ (fun a => (q a).field (i a)) (fun a => (q a).extra (i a)) :=
  (h.pairs i hi).product (h.fiber i hi)

theorem total : Axes.Visible Γ (fun a => (q a).field (i a)) (fun a => (q a).total (i a)) :=
  (h.main i hi).sum (h.extra i hi)

theorem actionBlock (w : ∀ a, (q a).localGroup (i a))
    (hw : Scan.Table Γ (fun a => (w a).val)) :
    Reading Γ (fun a => (q a).field (i a)) (fun a => (q a).fiber (i a))
      (fun a => (q a).fiber (i a))
      (fun a => (1 : Matrix (Fin ((q a).P.p (i a)) × (q a).T (i a)) _ ((q a).P.K (i a))) ⊗ₖ
        (((q a).coupling (i a)).m (w a)).val) := by
  have u := h.tensor i hi
  apply Reading.kron u u (Reading.one (h.multiple i hi))
  intro β e x y hx hy
  let : ∀ z, Nonempty (Fin ((q (e z)).P.d (i (e z)))) :=
    fun z => ⟨⟨0,(q (e z)).P.hd _⟩⟩
  exact (u.reindex e).read (fun z => ((q (e z)).coupling (i (e z))).m (w (e z)))
    ((h.genuine i hi w hw).reindex e) x y hx hy

theorem weight (x y : ∀ a, ((q a).cuts (i a)).Slot)
    (hx : Num Γ (fun a => (x a).val)) (hy : Num Γ (fun a => (y a).val)) :
    Reading Γ (fun a => (q a).field (i a)) (fun a => (q a).fiber (i a))
      (fun a => (q a).fiber (i a)) (fun a => (q a).weight (i a) (x a) (y a)) := by
  intro β e u v hu hv
  let P := fun z => ∃ w, ((q (e z)).cuts (i (e z))).atlas.Edge (x (e z)) (y (e z)) w
  have c := h.cuts i hi
  apply cases_word (P := P) ((c.possible x y hx hy).reindex e)
  · let f := @Subtype.val β P
    let t := e ∘ f
    let w := fun z : Subtype P => z.property.choose
    have s := (c.reindex t).edge (fun z => x (t z)) (fun z => y (t z))
      (hx.reindex t) (hy.reindex t) w (fun z => z.property.choose_spec)
    have b := (h.reindex t).actionBlock _ (hi.reindex t) w s
    apply (b id (fun z => u (f z)) (fun z => v (f z)) (hu.reindex f) (hv.reindex f)).congr
    intro z
    dsimp only [Function.comp_apply,Family.weight,id_eq,t,Cut.Atlas.weight]
    rw [dite_eq_left z.property]
    rfl
  let f := @Subtype.val β fun z => ¬ P z
  apply ((h.fiber i hi).field.zero.reindex (e ∘ f)).congr
  intro z
  dsimp only [Function.comp_apply,Family.weight,Cut.Atlas.weight]
  rw [dite_eq_right z.property]
  rfl

theorem adjacency :
    Reading Γ (fun a => (q a).field (i a)) (fun a => (q a).extra (i a))
      (fun a => (q a).extra (i a))
      (fun a => Slices.internal ((q a).Place (i a)) ((q a).weight (i a))) := by
  apply Reading.internal (a := fun a => (q a).places (i a)) (h.regions i hi) (h.fiber i hi)
    (fun a => (q a).weight (i a))
  intro β e x y hx hy
  exact (h.reindex e).weight _ (hi.reindex e) x y hx hy

end Family.Visible
end GI.RAM.Auxiliary.SingleExponential.Lifts
