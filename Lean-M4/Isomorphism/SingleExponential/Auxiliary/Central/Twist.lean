import Isomorphism.SingleExponential.Auxiliary.Central.Entry

/-!
# The two local blocks

The inverse cubic block is obtained entrywise from the relation
`z² = -z - 1`. Consequently no full local matrix or inverse is
needed when forming a tensor entry. Only the nontrivial sign branch
uses division by two.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open Elimination Module ExtensionRows

open Central First.Quartic.LabelScheme

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {m n : α → ℕ}

variable {K : α → Ground} (h : Nonunit.Visible Γ (fun i => (K i).e))

namespace Entry

include h in
theorem diagonal {I : α → Type} [∀ i, DecidableEq (I i)]
    (x y : ∀ i, I i) (he : Num Γ (fun i => bit (x i = y i))) :
    Word Γ (fun i => (K i).scalar ((1 : Matrix (I i) (I i) (K i).F) (x i) (y i))) := by
  apply (select _ he (fun _ => 1) (fun _ => 0) h.one h.zero).congr
  intro i
  rw [Matrix.one_apply]

variable (hn : Num Γ n)
    (x y : ∀ i, Index (Fin (n i))) (hx : Component Γ x) (hy : Component Γ y)
    (a b : ∀ i, Fin (n i)) (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val))
    (hab : ∀ i, a i ≠ b i) (j : ∀ i, Point (a i) (b i))
    (hj : Num Γ (fun i => (j i).val.val))
    (c : ∀ i, (K i).Fˣ) (hc : ∀ i, c i ^ 2 = 1)

include h hn hx hy ha hb hj

private theorem twisted (ht : ∀ i, (2 : (K i).F) ≠ 0) :
    Word Γ (fun i => (K i).scalar (if (x i).2 then
      (-Clifford.z (K i).F (a i) (b i) (j i).val - 1) (x i).1 (y i).1 else
      Clifford.z (K i).F (a i) (b i) (j i).val (x i).1 (y i).1)) := by
  have hz := cubic h hn _ _ hx.subset hy.subset _ hj a b ha hb ht
  have hd := diagonal h _ _ (hx.subset.same hy.subset hn)
  apply (select _ hx.block _ _ (sub_row h.prime (neg_row h.prime hz) hd) hz).congr
  intro i
  simp only [Matrix.sub_apply,Matrix.neg_apply]

theorem pair (test : Num Γ (fun i => bit (c i = 1))) :
    Word Γ (fun i => (K i).scalar
      (Block.pair (Clifford.lift (hab i) (c i) (hc i) (j i)) (x i) (y i))) := by
  let L := fun i => Clifford.lift (hab i) (c i) (hc i) (j i)
  let M := fun i => if (x i).2 then (L i)⁻¹ else L i
  have value : Word Γ (fun i => (K i).scalar (M i (x i).1 (y i).1)) := by
    apply cases_word test
    · let e := @Subtype.val α (fun i => c i = 1)
      apply ((diagonal h _ _ (hx.subset.same hy.subset hn)).reindex e).congr
      intro i
      have he : L i.val = 1 := by
        apply Units.ext
        exact ite_eq_left i.property
      simp only [M,he,inv_one,ite_self,e,Function.comp_apply,Units.val_one]
    let e := @Subtype.val α (fun i => c i ≠ 1)
    have t : ∀ i, (2 : (K (e i)).F) ≠ 0 := fun i =>
      (Clifford.negative_case _ (hc _) i.property).2
    have lift (s : ∀ i, Index (Fin (n i))) (hs : Component Γ s) :
        Component (Γ.reindex e) (fun i => s (e i)) :=
      ⟨hs.subset.pull e id (fun _ _ => rfl),Num.reindex hs.block e⟩
    apply (twisted (h.reindex e) (hn.reindex e) _ _ (lift _ hx) (lift _ hy) _ _
      (ha.reindex e) (hb.reindex e) (fun i => j (e i)) (hj.reindex e) t).congr
    intro i
    have hm : (L (e i)).val = Clifford.z (K (e i)).F (a (e i)) (b (e i)) (j (e i)).val :=
      ite_eq_right i.property
    have hi : ((L (e i))⁻¹).val = -(L (e i)).val - 1 := by
      change (L (e i)).val ^ 2 = _
      rw [hm,pow_two,Clifford.z_square (t i) (hab _) (j _).property.1.symm (j _).property.2.symm]
    change _ = (K (e i)).scalar (M (e i) _ _)
    unfold M
    split <;> simp only [hi,hm,e]
  exact select _ (hx.block.same hy.block) _ (fun _ => 0) value h.zero

end Entry

end GI.RAM.Auxiliary.SingleExponential.Lifts
