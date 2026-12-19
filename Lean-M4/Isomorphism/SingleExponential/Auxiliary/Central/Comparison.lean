import GITheory.Auxiliary.SingleExponential.Central.Comparison
import Isomorphism.SingleExponential.Auxiliary.Central.Maps

/-!
# Comparison columns and extraction of the two diagonal blocks

The ordered test space begins with the original domain, followed by
the identity, projection and arrow labels. The ordered output space
begins with P and ends with the auxiliary space U.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open Elimination Module ExtensionRows

open GI.Auxiliary.SingleExponential.Central.Comparison
open scoped Native

namespace Comparison

abbrev extra (K : Ground) := K.line.sum (K.line.sum K.line)

abbrev domain {K : Ground} (d : Native K) := d.sum (extra K)

variable {α : Type} {Γ : Formula.Context α} {K : α → Ground}
    {p u d : ∀ i, Native (K i)} (a : Native.Visible Γ p) (b : Native.Visible Γ u)
    (h : Native.Visible Γ d)

theorem tail (r : Nonunit.Visible Γ (fun i => (K i).e)) :
    Native.Visible Γ (fun i => extra (K i)) :=
  let l := Native.Visible.line r
  l.sum (l.sum l)

include h

theorem tests : Native.Visible Γ (fun i => domain (d i)) := h.sum (tail h.field)

theorem unit : Word Γ (fun i => (domain (d i)).vector (0,1,0,0)) := by
  have l := Native.Visible.line h.field
  have one := Native.Visible.into h.field (fun _ => 1) h.field.one
  have z := l.pair l (fun _ => 0) (fun _ => 0) l.zero l.zero
  exact h.pair (tail h.field) _ _ h.zero (l.pair (l.sum l) _ _ one z)

theorem original (v : ∀ i, Central.Comparison.Test (K i).F (d i).V)
    (hv : Word Γ (fun i => (domain (d i)).vector (v i))) :
    Word Γ (fun i => (d i).vector (v i).1) := h.fst (tail h.field) v hv

theorem action (f : ∀ i, End (K i).F (d i).V)
    (hf : Word Γ (fun i => (d i).matrix (f i))) :
    Word Γ (fun i => (domain (d i)).matrix ((f i).prodMap LinearMap.id)) := by
  let m := fun i => (domain (d i)).n
  let w := fun z : Σ i, Fin (m i) => (domain (d z.1)).b z.2
  have t := tail h.field
  have c := h.liftFin m
  have e := t.liftFin m
  have r := (tests h).all
  have l := c.eval c (fun z => f z.1) (hf.liftFin m) (fun z => (w z).1) (c.fst e w r)
  exact (tests h).pack (b := fun i => domain (d i)) (fun i => (f i).prodMap LinearMap.id)
    (c.pair e _ _ l (c.snd e w r))

private theorem controls (v : ∀ i, Central.Comparison.Test (K i).F (d i).V)
    (hv : Word Γ (fun i => (domain (d i)).vector (v i))) :
    Word Γ (fun i => (K i).scalar (v i).2.1) ∧
    Word Γ (fun i => (K i).scalar ((v i).2.1 + (v i).2.2.1)) ∧
    Word Γ (fun i => (K i).scalar (v i).2.2.2) := by
  have l := Native.Visible.line h.field
  have q := h.snd (tail h.field) v hv
  have f := l.fst (l.sum l) (fun i => (v i).2) q
  have t := l.snd (l.sum l) (fun i => (v i).2) q
  have s := l.fst l (fun i => (v i).2.2) t
  have r := l.snd l (fun i => (v i).2.2) t
  exact ⟨Native.Visible.out h.field _ f,Native.Visible.out h.field _ (l.add _ _ f s),
    Native.Visible.out h.field _ r⟩

include a b

theorem columns (B : ∀ i, (d i).V →ₗ[(K i).F] RowEnd (K i).F (u i).V)
    (L : ∀ i, (p i).V →ₗ[(K i).F] (u i).V) (v : ∀ i, Central.Comparison.Test (K i).F (d i).V)
    (hv : Word Γ (fun i => (domain (d i)).vector (v i)))
    (hB : Word Γ (fun i => (u i).matrix (B i (v i).1).unop))
    (hL : Word Γ (fun i => (p i).table (u i) (L i))) :
    Word Γ (fun i => ((p i).sum (u i)).matrix (operator (B i) (L i) (v i)).unop) := by
  obtain ⟨hc,hπ,hr⟩ := controls h v hv
  let m := fun i => ((p i).sum (u i)).n
  let z := fun j : Σ i, Fin (m i) => ((p j.1).sum (u j.1)).b j.2
  have l := a.liftFin m
  have r := b.liftFin m
  have A := l.fst r z (a.sum b).all
  have U := l.snd r z (a.sum b).all
  have first := l.scale (fun j => (z j).1) A _ (hπ.liftFin m)
  have y := r.eval r (fun j => (B j.1 (v j.1).1).unop) (hB.liftFin m) _ U
  have y' := r.scale _ U _ (hc.liftFin m)
  have w := l.eval r (fun j => L j.1) (hL.liftFin m) _ A
  have w' := r.scale _ w _ (hr.liftFin m)
  exact (a.sum b).pack (b := fun i => (p i).sum (u i))
    (fun i => (operator (B i) (L i) (v i)).unop)
    (l.pair r _ _ first (r.add _ _ (r.add _ _ y y') w'))

omit h in
theorem firstBlock (Z : ∀ i, (RowEnd (K i).F ((p i).V × (u i).V))ˣ)
    (hZ : Word Γ (fun i => ((p i).sum (u i)).matrix (Z i).val.unop)) :
    Word Γ (fun i => (p i).matrix (first (Z i))) := by
  let m := fun i => (p i).n
  have l := a.liftFin m
  have r := b.liftFin m
  have c := l.sum r
  have x := l.pair r _ _ a.all r.zero
  have y := c.eval c (fun j => (Z j.1).val.unop) (hZ.liftFin m) _ x
  exact a.pack (b := p) (fun i => first (Z i)) (l.fst r _ y)

omit h in
theorem secondBlock (Z : ∀ i, (RowEnd (K i).F ((p i).V × (u i).V))ˣ)
    (hZ : Word Γ (fun i => ((p i).sum (u i)).matrix (Z i).val.unop)) :
    Word Γ (fun i => (u i).matrix (second (Z i))) := by
  let m := fun i => (u i).n
  have l := a.liftFin m
  have r := b.liftFin m
  have c := l.sum r
  have x := l.pair r _ _ l.zero b.all
  have y := c.eval c (fun j => (Z j.1).val.unop) (hZ.liftFin m) _ x
  exact b.pack (b := u) (fun i => second (Z i)) (l.snd r _ y)

end Comparison

end GI.RAM.Auxiliary.SingleExponential.Lifts
