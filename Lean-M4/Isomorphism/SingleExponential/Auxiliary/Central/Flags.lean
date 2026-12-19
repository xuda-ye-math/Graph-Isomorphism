import Isomorphism.SingleExponential.Auxiliary.Central.Color

/-!
# Moving tests and reading the diagonal colors

An argument label has three fixed parts and one moving part. Only
the final color changes under the permutation of the input letters.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Position.Batches
open Elimination Module ExtensionRows Central

namespace Axes.Visible

variable {α : Type} {Γ : Formula.Context α} {K : α → Ground}
    {I J : α → Type} {a : ∀ i, Axes (I i)} {b : ∀ i, Axes (J i)}

theorem mapRight (h : Visible Γ K a)
    (v : ∀ i, I i ⊕ J i)
    (hv : Num Γ (fun i => (((a i).sum (b i)).number (v i)).val))
    (f : ∀ i, J i → J i)
    (hf : ∀ {β : Type} (e : β → α) (x : ∀ z, J (e z)),
      Num (Γ.reindex e) (fun z => ((b (e z)).number (x z)).val) →
      Num (Γ.reindex e) (fun z => ((b (e z)).number (f (e z) (x z))).val)) :
    Num Γ (fun i => (((a i).sum (b i)).number ((v i).map id (f i))).val) := by
  apply h.branch (b := b) v hv
  · intro β e x he hx
    apply Word.congr hx
    intro z
    dsimp only
    rw [he z,Sum.map_inl,Axes.left]
    rfl
  intro β e x he hx
  apply Word.congr ((h.size.reindex e).add (hf e x hx))
  intro z
  dsimp only [Function.comp_apply]
  rw [he z,Sum.map_inr,Axes.right]

end Axes.Visible

namespace Family.Visible

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {q : α → Family}

variable (h : Visible Γ q)
include h

theorem transport (g : ∀ a, (q a).v.G) (hg : Scan.Table Γ (fun a => (q a).v.act (g a)))
    (x : ∀ a, (q a).Color)
    (hx : Num Γ (fun a => ((q a).palette.number (x a)).val)) :
    Num Γ (fun a => ((q a).palette.number
      (Coloring.move _ ((q a).v.act (g a)⁻¹) (x a))).val) := by
  have t : PermList Γ (fun a => [PaintRAM.table (q a).letters ((q a).v.act (g a)⁻¹)]) := by
    apply Word.congr ((PermList.empty _).cons (hg.inv h.degree))
    intro a
    dsimp only
    rw [← map_inv]
    exact (Scalar.ordered [(g a)⁻¹] (q a).v.act).symm
  have m := PaintRAM.atIndex (fun a => (q a).letters) h.cardFin h.powFin
    (fun a => (q a).v.act (g a)⁻¹) (t.get h.cardFin (i := fun _ => 0) (Num.const _ 0))
    (fun a => (q a).palette.number (x a)) hx
  apply m.congr
  intro a
  change (((q a).palette.number.permCongr _ ((q a).palette.number (x a)))).val = _
  rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]

theorem markMove (g : ∀ a, (q a).v.G) (hg : Scan.Table Γ (fun a => (q a).v.act (g a)))
    (l : ∀ a, Marks (Fin (q a).v.n))
    (hl : Num Γ (fun a => ((q a).marks.number (l a)).val)) :
    Num Γ (fun a => ((q a).marks.number ((Central.marks (q a).v.act).act (l a) (g a))).val) := by
  apply h.letterAxis.mapRight (b := fun a => (q a).palette.product (q a).palette) l hl
    (fun a => Prod.map id (Coloring.move _ ((q a).v.act (g a)⁻¹)))
  intro β e x hx
  have d := h.reindex e
  have p := d.palette
  have u := p.first (a := fun z => (q (e z)).palette) x hx
  have v := p.second (a := fun z => (q (e z)).palette) x hx
  exact p.pair (a := fun z => (q (e z)).palette) _ _ u
    (d.transport _ (Word.reindex hg e) (fun z => (x z).2) v)

theorem expandedMove (g : ∀ a, (q a).v.G) (hg : Scan.Table Γ (fun a => (q a).v.act (g a)))
    (l : ∀ a, Fin 4 ⊕ Central.Tests (Fin (q a).v.n))
    (hl : Num Γ (fun a => ((q a).expanded.number (l a)).val)) :
    Num Γ (fun a => ((q a).expanded.number
      ((Encoding.extra 4 (Central.tests (q a).v.act)).act (l a) (g a))).val) := by
  apply (h.constant 4).mapRight (b := fun a => (q a).tests) l hl
    (fun a x => (Central.tests (q a).v.act).act x (g a))
  intro β e x hx
  apply ((h.reindex e).constant 6).mapRight (b := fun z => (q (e z)).marks) x hx
    (fun z l => (Central.marks (q (e z)).v.act).act l (g (e z)))
  intro γ f y hy
  exact ((h.reindex e).reindex f).markMove _ (Word.reindex (Word.reindex hg e) f) y hy

variable (i : ∀ a, (q a).I) (hi : Num Γ (fun a => (q a).rank (i a)))
include hi

theorem flag (l : ∀ a, Marks (Fin (q a).v.n))
    (hl : Num Γ (fun a => ((q a).marks.number (l a)).val))
    (z : ∀ a, ((q a).marking (i a)).Z)
    (hz : Num Γ (fun a => (((q a).pairs (i a)).number (z a)).val)) :
    Num Γ (fun a => bit (((q a).marking (i a)).flag (l a) (z a))) := by
  apply h.letterAxis.branch (b := fun a => (q a).palette.product (q a).palette) l hl
  · intro β e x he hx
    have c := h.cuts i hi
    have t := (h.regions i hi).second (a := fun a => (q a).places (i a)) z hz
    have s := (c.read (fun a => (z a).2) t).1
    apply Word.congr ((s.reindex e).mem x hx)
    intro a
    dsimp only
    rw [he a]
    rfl
  intro β e x he hx
  have p := h.palette.reindex e
  have u := p.first (a := fun a => (q (e a)).palette) x hx
  have v := p.second (a := fun a => (q (e a)).palette) x hx
  apply Word.congr ((h.reindex e).row _ (hi.reindex e) _ (hz.reindex e)
    (fun a => (x a).1) (fun a => (x a).2) u v)
  intro a
  dsimp only
  rw [he a]

open scoped Classical in
theorem color (l : ∀ a, Marks (Fin (q a).v.n))
    (hl : Num Γ (fun a => ((q a).marks.number (l a)).val))
    (z : ∀ a, ((q a).marking (i a)).Z)
    (hz : Num Γ (fun a => (((q a).pairs (i a)).number (z a)).val)) :
    Word Γ (fun a => ((q a).field (i a)).scalar
      (((q a).marking (i a)).color ((q a).P.K (i a)) (l a) (z a))) :=
  let hK := (h.atLabel i hi).arithmetic
  Entry.select (K := fun a => (q a).field (i a)) _ (h.flag i hi l hl z hz)
    (fun _ => 1) (fun _ => 0) hK.one hK.zero

end Family.Visible
end GI.RAM.Auxiliary.SingleExponential.Lifts
