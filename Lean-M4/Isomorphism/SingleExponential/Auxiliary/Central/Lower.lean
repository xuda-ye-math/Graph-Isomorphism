import Isomorphism.SingleExponential.Auxiliary.Central.Travel

/-!
# The field change tests as actual operators

To read the copy arrow at a main coordinate, follow its listed
representative and undo the prescribed transport. At an added
coordinate the arrow vanishes. Matrix multiplication on the added
space uses the scalar operations in its own field.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Position.Batches
open Elimination Module ExtensionRows Central

namespace Family

variable (q : Family) (i : q.I)

abbrev arrow (o : q.Transitive i) (w : q.P.W) : (q.attached i).V :=
  Sum.elim ((q.expansion i o).copies w) 0

abbrev columns := (q.coupling i).columns (Fin (q.P.p i))

end Family

namespace Family.Visible

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {q : α → Family}

variable (h : Visible Γ q)
include h

variable (i : ∀ a, (q a).I) (hi : Num Γ (fun a => (q a).rank (i a)))
include hi

theorem copyValue (o : ∀ a, (q a).Transitive (i a))
    (w : ∀ a, (q a).P.W) (hw : Word Γ (fun a => (q a).original.vector (w a)))
    (x : ∀ a, ((q a).expansion (i a) (o a)).Z)
    (hx : Num Γ (fun a => (((q a).main (i a)).number (x a)).val)) :
    Word Γ (fun a => ((q a).field (i a)).scalar
      (((q a).expansion (i a) (o a)).copies (w a) (x a))) := by
  have s := h.axis i hi
  have t := s.first (a := fun a => (q a).places (i a)) x hx
  have u := s.second (a := fun a => (q a).places (i a)) x hx
  let g := fun a => (q a).tail (i a) (x a).1
  have hg := h.tail i hi (fun a => (x a).1) t
  let j := fun a => (q a).P.ρ.act (i a) (g a)
  have hj := h.act i hi g hg
  have z := h.pieces.get w hw j hj
  have b := h.backward i hi j hj g hg (fun _ => rfl) (fun a => w a (j a)) z
  exact (h.coordinates i hi s).get _ b (fun a => (x a).2) u

theorem arrow (o : ∀ a, (q a).Transitive (i a))
    (w : ∀ a, (q a).P.W) (hw : Word Γ (fun a => (q a).original.vector (w a))) :
    Word Γ (fun a => ((q a).attached (i a)).vector ((q a).arrow (i a) (o a) (w a))) := by
  apply (h.coordinates i hi (h.total i hi)).pack (fun a => (q a).arrow (i a) (o a) (w a))
  intro β Δ e r x hx
  have p := h.pull e r.port r.value
  have b := hi.pull e r.port r.value
  apply (p.main _ b).branch (b := fun z => (q (e z)).extra (i (e z))) x hx
  · intro γ f y hy t
    have c := (p.reindex f).copyValue _ (b.reindex f) (fun z => o (e (f z)))
      (fun z => w (e (f z))) ((hw.pull e r.port r.value).reindex f) y t
    apply c.congr
    intro z
    dsimp only
    rw [hy z]
    rfl
  intro γ f y hy t
  apply ((p.atLabel _ b).arithmetic.zero.reindex f).congr
  intro z
  dsimp only [Function.comp_apply]
  rw [hy z]
  rfl

variable (v : ∀ a, ((q a).attached (i a)).V)
    (hv : Word Γ (fun a => ((q a).attached (i a)).vector (v a)))
include hv

theorem primitive :
    Word Γ (fun a => ((q a).attached (i a)).vector
      (((q a).field (i a)).generator • v a)) := by
  have b := h.coordinates i hi (h.total i hi)
  apply b.pack (fun a => ((q a).field (i a)).generator • v a)
  intro β Δ e r x hx
  have z := (b.pull e r.port r.value).get (fun a => v (e a)) (hv.pull e r.port r.value) x hx
  have p := (h.atLabel i hi).arithmetic.weaken r
  exact p.mul _ _ (Ground.visible (K := fun z => (q (e z)).field (i (e z))) p) z

theorem columns (l : ∀ a, Central.Tests (Fin (q a).v.n))
    (hl : Num Γ (fun a => ((q a).tests.number (l a)).val)) :
    Word Γ (fun a => ((q a).attached (i a)).vector ((q a).columns (i a) (l a) (v a))) := by
  have b := h.coordinates i hi (h.total i hi)
  apply b.pack (fun a => (q a).columns (i a) (l a) (v a))
  intro β Δ e r y hy
  have p := h.pull e r.port r.value
  have j := hi.pull e r.port r.value
  let m := fun z x => v (e z) x * (q (e z)).op (i (e z)) (l (e z)) x (y z)
  apply (p.total _ j).sumScalars m
  intro γ Θ f t x hx
  have d := p.pull f t.port t.value
  have k := j.pull f t.port t.value
  have a := (b.pull (e ∘ f) (t.port ∘ r.port)
    (fun k z => (t.value (r.port k) z).trans (r.value k _))).get
      (fun z => v (e (f z))) ((hv.pull e r.port r.value).pull f t.port t.value) x hx
  have c := d.op _ k _ ((hl.pull e r.port r.value).pull f t.port t.value) id x
    (fun z => y (f z)) hx (hy.pull f t.port t.value)
  exact (d.atLabel _ k).arithmetic.mul _ _ a c

end Family.Visible
end GI.RAM.Auxiliary.SingleExponential.Lifts
