import Isomorphism.SingleExponential.Auxiliary.Central.Blocks

/-!
# Controlled matrix entries

A repeated block is read only at matching places. The two endpoint
tests restrict it further to the final cut, and the insertion map
lands at the initial cut.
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

theorem filter {M : ∀ i, Matrix (P i) (Q i) (K i).F}
    (hK : Nonunit.Visible Γ (fun i => (K i).e))
    (c : α → Prop) [∀ i, Decidable (c i)] (hc : Num Γ (fun i => bit (c i)))
    (m : Reading Γ K p r M) :
    Reading Γ K p r (fun i => if c i then M i else 0) := by
  intro β e x y hx hy
  apply (Entry.select (K := K ∘ e) (fun z => c (e z)) (hc.reindex e)
    (fun z => M (e z) (x z) (y z)) (fun _ => 0) (m e x y hx hy) (hK.zero.reindex e)).congr
  intro z
  by_cases h : c (e z) <;> simp only [Function.comp_apply,h,ite_true,ite_false,Matrix.zero_apply]

theorem table (v : Axes.Visible Γ K p) (w : Axes.Visible Γ K r)
    (M : ∀ i, I i → J i → Matrix (P i) (Q i) (K i).F)
    (hm : ∀ {β : Type} (e : β → α) (x : ∀ z, I (e z)) (y : ∀ z, J (e z)),
      Num (Γ.reindex e) (fun z => ((a (e z)).number (x z)).val) →
      Num (Γ.reindex e) (fun z => ((b (e z)).number (y z)).val) →
      Reading (Γ.reindex e) (K ∘ e) (fun z => p (e z)) (fun z => r (e z))
        (fun z => M (e z) (x z) (y z))) :
    Reading Γ K (fun i => (a i).product (p i)) (fun i => (b i).product (r i))
      (fun i => Slices.table (M i)) := by
  intro β e x y hx hy
  have u := v.reindex e
  have t := w.reindex e
  have x₁ := u.first (a := fun z => a (e z)) x hx
  have y₁ := t.first (a := fun z => b (e z)) y hy
  have x₂ := u.second (a := fun z => a (e z)) x hx
  have y₂ := t.second (a := fun z => b (e z)) y hy
  exact hm e _ _ x₁ y₁ id _ _ x₂ y₂

variable [∀ i, DecidableEq (I i)]
    (u : Axes.Visible Γ K b) (v : Axes.Visible Γ K p)

include u v

theorem internal (M : ∀ i, J i → J i → Matrix (P i) (P i) (K i).F)
    (hm : ∀ {β : Type} (e : β → α) (x y : ∀ z, J (e z)),
      Num (Γ.reindex e) (fun z => ((b (e z)).number (x z)).val) →
      Num (Γ.reindex e) (fun z => ((b (e z)).number (y z)).val) →
      Reading (Γ.reindex e) (K ∘ e) (fun z => p (e z)) (fun z => p (e z))
        (fun z => M (e z) (x z) (y z))) :
    Reading Γ K (fun i => ((a i).product (b i)).product (p i))
      (fun i => ((a i).product (b i)).product (p i))
      (fun i => Slices.internal (I i) (M i)) := by
  apply table (a := fun i => (a i).product (b i)) (b := fun i => (a i).product (b i)) v v
    (fun i x y => if x.1 = y.1 then M i x.2 y.2 else 0)
  intro β e x y hx hy
  have t := u.reindex e
  have x₁ := t.first (a := fun z => a (e z)) x hx
  have y₁ := t.first (a := fun z => a (e z)) y hy
  have x₂ := t.second (a := fun z => a (e z)) x hx
  have y₂ := t.second (a := fun z => a (e z)) y hy
  exact filter t.field _ (Axes.same (a := fun z => a (e z)) x₁ y₁) (hm e _ _ x₂ y₂)

variable [∀ i, DecidableEq (J i)] (j : ∀ i, J i) (hj : Num Γ (fun i => ((b i).number (j i)).val))
include hj

theorem target {M : ∀ i, Matrix (P i) (P i) (K i).F} (m : Reading Γ K p p M) :
    Reading Γ K (fun i => ((a i).product (b i)).product (p i))
      (fun i => ((a i).product (b i)).product (p i))
      (fun i => Slices.target (I i) (j i) (M i)) := by
  apply internal (a := a) u v (fun i x y => if x = j i ∧ y = j i then M i else 0)
  intro β e x y hx hy
  have eq (x : ∀ z, J (e z)) (t : Num (Γ.reindex e) (fun z => ((b (e z)).number (x z)).val)) :=
    Axes.same (a := fun z => b (e z)) (x := x) (y := fun z => j (e z)) t (hj.reindex e)
  exact filter (u.reindex e).field _ (bit_and (eq x hx) (eq y hy)) (reindex m e)

theorem attach (w : Axes.Visible Γ K r) {M : ∀ i, Matrix (P i) (Q i) (K i).F}
    (m : Reading Γ K p r M) :
    Reading Γ K (fun i => (a i).product (p i)) (fun i => ((a i).product (b i)).product (r i))
      (fun i => Slices.attach (I i) (j i) (M i)) := by
  apply table (a := a) (b := fun i => (a i).product (b i)) v w
    (fun i x y => if y = (x,j i) then M i else 0)
  intro β e x y hx hy
  have t := u.reindex e
  have z := t.pair (a := fun z => a (e z)) x (fun z => j (e z)) hx (hj.reindex e)
  exact filter t.field _ (Axes.same (a := fun z => (a (e z)).product (b (e z))) hy z) (reindex m e)

end Reading
end GI.RAM.Auxiliary.SingleExponential.Lifts
