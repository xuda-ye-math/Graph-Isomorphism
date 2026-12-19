import Isomorphism.SingleExponential.Auxiliary.Central.Junction

/-!
# Reading the terminal tests and insertion

These entries require only equality of coordinates, cyclic successor,
and the test for the first position in the chosen product ordering.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Position.Batches
open Elimination Module ExtensionRows Central

open scoped Kronecker

namespace Reading

variable {α β : Type} {Γ : Formula.Context α} {K : α → Ground}
    {I J P Q : α → Type} {a : ∀ i, Axes (I i)} {b : ∀ i, Axes (J i)}
    {p : ∀ i, Axes (P i)} {r : ∀ i, Axes (Q i)}

theorem successor {n : ℕ} (i : Fin n) :
    (finRotate n i).val = if i.val + 1 = n then 0 else i.val + 1 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [coe_finRotate]
    exact if_congr (by rw [← Fin.val_inj,Fin.val_last,Nat.succ_inj]) rfl rfl

variable [∀ i, DecidableEq (I i)] (h : Axes.Visible Γ K a)
include h

theorem rotate : Reading Γ K a a (fun i => Terminal.rotate (a i).number) := by
  intro β e x y hx hy
  have v := h.reindex e
  have s := hx.add (Num.const _ 1)
  have next : Num (Γ.reindex e) (fun z =>
      ((a (e z)).number (Terminal.next (a (e z)).number (x z))).val) := by
    apply (s.iteEq v.size (Num.const _ 0) s).congr
    intro z
    rw [Terminal.next_apply,successor]
  exact Entry.select (K := K ∘ e) _ (Axes.same (a := fun z => a (e z)) next hy)
    (fun _ => 1) (fun _ => 0) v.field.one v.field.zero

theorem gate : Reading Γ K a a (fun i => Terminal.gate (a i).number) := by
  intro β e x y hx hy
  have c := (h.reindex e).field
  have u := Entry.select (K := K ∘ e) _ (bit_isZero hx) (fun _ => 1) (fun _ => 0) c.one c.zero
  apply (Entry.select (K := K ∘ e) _ (Axes.same (a := fun z => a (e z)) hx hy) _
    (fun _ => 0) u c.zero).congr
  intro z
  dsimp only [Function.comp_apply,Terminal.gate]
  rw [Matrix.diagonal_apply]

theorem copy [∀ i, DecidableEq (J i)] [∀ i, DecidableEq (P i)]
    (g : Axes.Visible Γ K b) :
    Reading Γ K (fun i => (p i).product (b i))
      (fun i => ((p i).product (a i)).product ((b i).product (a i)))
      (fun i => Insertion.copy (K i).F (P i) (J i) (I i)) := by
  intro β e x y hx hy
  let f := fun z => p (e z)
  let d := fun z => b (e z)
  let t := fun z => a (e z)
  have u := h.reindex e
  have v := g.reindex e
  have w := v.product u
  have yp := w.first (a := fun z => (f z).product (t z)) y hy
  have yd := w.second (a := fun z => (f z).product (t z)) y hy
  have ep := Axes.same (a := f) (v.first (a := f) x hx)
    (u.first (a := f) (fun z => (y z).1) yp)
  have ed := Axes.same (a := d) (v.second (a := f) x hx)
    (u.first (a := d) (fun z => (y z).2) yd)
  have et := Axes.same (a := t) (u.second (a := f) (fun z => (y z).1) yp)
    (u.second (a := d) (fun z => (y z).2) yd)
  exact Entry.select (K := K ∘ e) _ (bit_and ep (bit_and ed et))
    (fun _ => 1) (fun _ => 0) u.field.one u.field.zero

end Reading
end GI.RAM.Auxiliary.SingleExponential.Lifts
