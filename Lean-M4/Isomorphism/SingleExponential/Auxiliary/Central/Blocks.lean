import Isomorphism.SingleExponential.Auxiliary.Central.Flags

/-!
# Reading operator blocks

The two indices may be on different axes. Reindexing the input lets
the same entry formula serve on either branch of a direct sum.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Position.Batches
open Elimination Module ExtensionRows Central

open scoped Kronecker

variable {α β : Type} {Γ : Formula.Context α} {K : α → Ground}
    {I J P Q : α → Type} {a : ∀ i, Axes (I i)} {b : ∀ i, Axes (J i)}
    {p : ∀ i, Axes (P i)} {r : ∀ i, Axes (Q i)}

def Reading (Γ : Formula.Context α) (K : α → Ground)
    (a : ∀ i, Axes (I i)) (b : ∀ i, Axes (J i)) (M : ∀ i, Matrix (I i) (J i) (K i).F) :=
  ∀ ⦃β : Type⦄ (e : β → α) (x : ∀ z, I (e z)) (y : ∀ z, J (e z)),
    Num (Γ.reindex e) (fun z => ((a (e z)).number (x z)).val) →
    Num (Γ.reindex e) (fun z => ((b (e z)).number (y z)).val) →
    Word (Γ.reindex e) (fun z => (K (e z)).scalar (M (e z) (x z) (y z)))

namespace Reading

variable {M : ∀ i, Matrix (I i) (J i) (K i).F}
    (h : Axes.Visible Γ K a)

theorem reindex (g : Reading Γ K a b M) (e : β → α) :
    Reading (Γ.reindex e) (K ∘ e) (fun z => a (e z)) (fun z => b (e z)) (fun z => M (e z)) :=
  fun _ f => g (e ∘ f)

theorem zero (hK : Nonunit.Visible Γ (fun i => (K i).e)) :
    Reading Γ K a b (fun _ => 0) :=
  fun _ e _ _ _ _ => hK.zero.reindex e

include h

theorem one [∀ i, DecidableEq (I i)] :
    Reading Γ K a a (fun _ => 1) := by
  intro β e x y hx hy
  have c := (h.reindex e).field
  apply (Entry.select (K := K ∘ e) _ (Axes.same (a := fun z => a (e z)) hx hy)
    (fun _ => 1) (fun _ => 0) c.one c.zero).congr
  intro z
  dsimp only [Function.comp_apply]
  rw [Matrix.one_apply]

theorem blocks {A : ∀ i, Matrix (I i) (I i) (K i).F}
    {B : ∀ i, Matrix (I i) (J i) (K i).F}
    {C : ∀ i, Matrix (J i) (I i) (K i).F}
    {D : ∀ i, Matrix (J i) (J i) (K i).F}
    (hA : Reading Γ K a a A) (hB : Reading Γ K a b B)
    (hC : Reading Γ K b a C) (hD : Reading Γ K b b D) :
    Reading Γ K (fun i => (a i).sum (b i)) (fun i => (a i).sum (b i))
      (fun i => Matrix.fromBlocks (A i) (B i) (C i) (D i)) := by
  intro β e x y hx hy
  apply (h.reindex e).branch (b := fun z => b (e z)) x hx
  · intro γ f u hu pu
    apply ((h.reindex e).reindex f).branch (b := fun z => b (e (f z))) _ (hy.reindex f)
    · intro δ g v hv pv
      apply (hA (e ∘ f ∘ g) (fun z => u (g z)) v (pu.reindex g) pv).congr
      intro z
      dsimp only [Function.comp_apply]
      rw [hu,hv]
      rfl
    intro δ g v hv pv
    apply (hB (e ∘ f ∘ g) (fun z => u (g z)) v (pu.reindex g) pv).congr
    intro z
    dsimp only [Function.comp_apply]
    rw [hu,hv]
    rfl
  intro γ f u hu pu
  apply ((h.reindex e).reindex f).branch (b := fun z => b (e (f z))) _ (hy.reindex f)
  · intro δ g v hv pv
    apply (hC (e ∘ f ∘ g) (fun z => u (g z)) v (pu.reindex g) pv).congr
    intro z
    dsimp only [Function.comp_apply]
    rw [hu,hv]
    rfl
  intro δ g v hv pv
  apply (hD (e ∘ f ∘ g) (fun z => u (g z)) v (pu.reindex g) pv).congr
  intro z
  dsimp only [Function.comp_apply]
  rw [hu,hv]
  rfl

theorem join {A : ∀ i, Matrix (I i) (I i) (K i).F} {D : ∀ i, Matrix (J i) (J i) (K i).F}
    (hA : Reading Γ K a a A) (hD : Reading Γ K b b D) :
    Reading Γ K (fun i => (a i).sum (b i)) (fun i => (a i).sum (b i))
      (fun i => Slices.join (A i) (D i)) :=
  blocks (b := b) (B := fun _ => 0) (C := fun _ => 0) h hA
    (zero (K := K) h.field) (zero (K := K) h.field) hD

theorem send (hM : Reading Γ K a b M) :
    Reading Γ K (fun i => (a i).sum (b i)) (fun i => (a i).sum (b i))
      (fun i => Slices.send (M i)) :=
  blocks (b := b) (A := fun _ => 0) (C := fun _ => 0) (D := fun _ => 0) h
    (zero (K := K) h.field) hM (zero (K := K) h.field) (zero (K := K) h.field)

theorem kron (g : Axes.Visible Γ K b)
    {N : ∀ i, Matrix (P i) (Q i) (K i).F}
    (m : Reading Γ K p r N) (n : Reading Γ K a b M) :
    Reading Γ K (fun i => (p i).product (a i)) (fun i => (r i).product (b i))
      (fun i => N i ⊗ₖ M i) := by
  intro β e x y hx hy
  have u := h.reindex e
  have v := g.reindex e
  have x₁ := u.first (a := fun i => p (e i)) x hx
  have y₁ := v.first (a := fun i => r (e i)) y hy
  have x₂ := u.second (a := fun i => p (e i)) x hx
  have y₂ := v.second (a := fun i => r (e i)) y hy
  exact u.field.mul _ _ (m e _ _ x₁ y₁) (n e _ _ x₂ y₂)

theorem mark [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (P i)]
    (f : ∀ i, P i → (K i).F)
    (hf : ∀ {β : Type} (e : β → α) (x : ∀ z, P (e z)),
      Num (Γ.reindex e) (fun z => ((p (e z)).number (x z)).val) →
      Word (Γ.reindex e) (fun z => (K (e z)).scalar (f (e z) (x z)))) :
    Reading Γ K (fun i => (p i).product (a i)) (fun i => (p i).product (a i))
      (fun i => Slices.mark (I i) (f i)) := by
  intro β e x y hx hy
  have u := h.reindex e
  have eq := Axes.same (a := fun z => (p (e z)).product (a (e z))) hx hy
  have k := hf e (fun i => (x i).1) (u.first (a := fun i => p (e i)) x hx)
  apply (Entry.select (K := K ∘ e) _ eq (fun i => f (e i) (x i).1) (fun _ => 0) k u.field.zero).congr
  intro z
  dsimp only [Function.comp_apply,Slices.mark]
  rw [Matrix.diagonal_apply]

end Reading
end GI.RAM.Auxiliary.SingleExponential.Lifts
