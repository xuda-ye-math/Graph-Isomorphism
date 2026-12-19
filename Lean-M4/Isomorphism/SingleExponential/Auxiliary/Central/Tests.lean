import Isomorphism.SingleExponential.Auxiliary.Central.Weight

/-!
# The complete operator family for one refined orbit

Read an arbitrary entry of the six fixed tests or the common diagonal
tests. The formulas depend on the corresponding visible label and two
axis numbers.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Position.Batches
open Elimination Module ExtensionRows Central

namespace Family

variable (q : Family) (i : q.I)

abbrev op := (q.coupling i).op (Fin (q.P.p i))

end Family

namespace Family.Visible

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {q : α → Family}

variable (h : Visible Γ q)
include h

variable (i : ∀ a, (q a).I) (hi : Num Γ (fun a => (q a).rank (i a)))
include hi

theorem fixedOp (k : Fin 6) :
    Reading Γ (fun a => (q a).field (i a)) (fun a => (q a).total (i a))
      (fun a => (q a).total (i a)) (fun a => (q a).op (i a) (.inl k)) := by
  have b := h.main i hi
  have m := h.multiple i hi
  have t := h.tensor i hi
  have v := h.fiber i hi
  have r := h.regions i hi
  have s := h.cuts i hi
  let f := fun a => ((q a).cuts (i a)).atlas.finish
  let j := fun a => ((q a).cuts (i a)).atlas.start
  let a := fun a => (q a).places (i a)
  let d := fun a => (q a).extra (i a)
  let K := fun a => (q a).field (i a)
  have z := Reading.zero (K := K) (a := fun a => (q a).main (i a))
    (b := fun a => (q a).main (i a)) b.field
  match k with
  | 0 =>
    exact Reading.one (h.total i hi)
  | 1 =>
    exact Reading.join b (Reading.one b)
      (Reading.zero (K := K) (a := d) (b := d) b.field)
  | 2 =>
    exact Reading.join b z (h.adjacency i hi)
  | 3 =>
    exact Reading.join b z (Reading.target (a := a) r v f s.finish
      (Reading.kron t t (Reading.one m) (Reading.gate t)))
  | 4 =>
    exact Reading.join b z (Reading.target (a := a) r v f s.finish
      (Reading.kron t t (Reading.one m) (Reading.rotate t)))
  | 5 =>
    exact Reading.send b (Reading.attach (a := a) r (h.axis i hi) j s.start v
      (Reading.copy (p := fun a => (q a).firstAxis (i a)) (h.partner i hi) (h.secondAxis i hi)))

theorem painted (l : ∀ a, Marks (Fin (q a).v.n))
    (hl : Num Γ (fun a => ((q a).marks.number (l a)).val)) :
    Reading Γ (fun a => (q a).field (i a)) (fun a => (q a).total (i a))
      (fun a => (q a).total (i a)) (fun a => (q a).op (i a) (.inr (l a))) := by
  let f := fun a => ((q a).marking (i a)).color ((q a).P.K (i a)) (l a)
  apply Reading.join (h.main i hi) (b := fun a => (q a).extra (i a)) (A := fun a =>
      Slices.mark ((q a).P.Axes (i a)) (fun j => f a (((q a).marking (i a)).start j)))
    (D := fun a => Slices.mark (Coupling.Fiber (Fin ((q a).P.p (i a)))
      (Fin ((q a).P.d (i a))) ((q a).T (i a))) (f a))
  · apply Reading.mark (p := fun a => (q a).places (i a)) (h.axis i hi)
    intro β e x hx
    have s := (h.regions i hi).reindex e
    have t := s.pair (a := fun a => (q (e a)).places (i (e a))) x
      (fun a => ((q (e a)).cuts (i (e a))).atlas.start) hx ((h.cuts i hi).start.reindex e)
    exact (h.reindex e).color _ (hi.reindex e) _ (hl.reindex e) _ t
  apply Reading.mark (p := fun a => (q a).pairs (i a)) (h.fiber i hi)
  intro β e x hx
  exact (h.reindex e).color _ (hi.reindex e) _ (hl.reindex e) x hx

theorem op (l : ∀ a, Central.Tests (Fin (q a).v.n))
    (hl : Num Γ (fun a => ((q a).tests.number (l a)).val)) :
    Reading Γ (fun a => (q a).field (i a)) (fun a => (q a).total (i a))
      (fun a => (q a).total (i a)) (fun a => (q a).op (i a) (l a)) := by
  intro β e x y hx hy
  apply ((h.constant 6).reindex e).branch (b := fun z => (q (e z)).marks)
    (fun z => l (e z)) (hl.reindex e)
  · intro γ f k hk t
    let w := fun z j => ((q (e (f z))).field (i (e (f z)))).scalar
      ((q (e (f z))).op (i (e (f z))) (.inl j) (x (f z)) (y (f z)))
    have r (j : Fin 6) : Word ((Γ.reindex e).reindex f) (fun z => w z j) :=
      h.fixedOp i hi j (e ∘ f) _ _ (hx.reindex f) (hy.reindex f)
    apply (Axes.choose k t w r).congr
    intro z
    dsimp only [w]
    rw [hk z]
  intro γ f a ha t
  have r := (h.reindex (e ∘ f)).painted _ (hi.reindex (e ∘ f)) a t
  apply (r id (fun z => x (f z)) (fun z => y (f z)) (hx.reindex f) (hy.reindex f)).congr
  intro z
  dsimp only [Function.comp_apply,id_eq]
  rw [ha z]

end Family.Visible
end GI.RAM.Auxiliary.SingleExponential.Lifts
