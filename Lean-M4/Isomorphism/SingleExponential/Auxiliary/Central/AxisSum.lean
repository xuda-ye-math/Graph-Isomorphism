import Isomorphism.SingleExponential.Auxiliary.Central.Tensor

/-!
# Numbering sums of matrix axes

Apply each program to the original input on the corresponding side of
a sum. Fixed finite tags admit a finite choice of word formulas.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Position.Batches
open Elimination Module ExtensionRows Central

namespace Axes

abbrev sum {I J : Type} (a : Axes I) (b : Axes J) : Axes (I ⊕ J) :=
  ⟨a.size + b.size,(a.number.sumCongr b.number).trans finSumFinEquiv⟩

theorem left {I J : Type} (a : Axes I) (b : Axes J) (i : I) :
    ((a.sum b).number (.inl i)).val = (a.number i).val := by
  simp only [sum,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,
    finSumFinEquiv_apply_left,Fin.val_castAdd]

theorem right {I J : Type} (a : Axes I) (b : Axes J) (j : J) :
    ((a.sum b).number (.inr j)).val = a.size + (b.number j).val := by
  simp only [sum,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inr,
    finSumFinEquiv_apply_right,Fin.val_natAdd]

variable {α β : Type} {Γ : Formula.Context α} {K : α → Ground}
    {I J : α → Type} {a : ∀ i, Axes (I i)} {b : ∀ i, Axes (J i)}

theorem same {x y : ∀ i, I i}
    (hx : Num Γ (fun i => ((a i).number (x i)).val))
    (hy : Num Γ (fun i => ((a i).number (y i)).val)) :
    Num Γ (fun i => bit (x i = y i)) := by
  apply (First.Quartic.LabelScheme.bit_eq_num hx hy).congr
  exact fun _ => by rw [Fin.val_inj,Equiv.apply_eq_iff_eq]

theorem choose {m : ℕ} (j : α → Fin m) (hj : Num Γ (fun i => (j i).val))
    (w : α → Fin m → Bits) (hw : ∀ k, Word Γ (fun i => w i k)) :
    Word Γ (fun i => w i (j i)) := by
  suffices h : ∀ l : List (Fin m), ∃ v, Word Γ v ∧ ∀ i, j i ∈ l → v i = w i (j i) by
    obtain ⟨v,hv,e⟩ := h (List.finRange m)
    exact hv.congr fun i => e i (List.mem_finRange _)
  intro l
  induction l with
  | nil => exact ⟨_,Word.const _ [],fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons k l ih =>
    obtain ⟨v,hv,e⟩ := ih
    refine ⟨_,Word.iteEq hj (Num.const _ k.val) (hw k) hv,?_⟩
    intro i hi
    by_cases h : j i = k
    · rw [h,ite_eq_left rfl]
    rw [ite_eq_right (mt Fin.ext h)]
    exact e _ ((List.mem_cons.mp hi).resolve_left h)

namespace Visible

variable (h : Visible Γ K a)
include h

theorem reindex (e : β → α) : Visible (Γ.reindex e) (K ∘ e) (fun i => a (e i)) :=
  h.pull e id (fun _ _ => rfl)

theorem sum (g : Visible Γ K b) : Visible Γ K (fun i => (a i).sum (b i)) :=
  ⟨h.field,h.size.add g.size⟩

omit h in
theorem pair (g : Visible Γ K b) (x : ∀ i, I i) (y : ∀ i, J i)
    (hx : Num Γ (fun i => ((a i).number (x i)).val))
    (hy : Num Γ (fun i => ((b i).number (y i)).val)) :
    Num Γ (fun i => (((a i).product (b i)).number (x i,y i)).val) :=
  hy.add (g.size.mul hx)

theorem branch (v : ∀ i, I i ⊕ J i)
    (hv : Num Γ (fun i => (((a i).sum (b i)).number (v i)).val)) {w : α → Bits}
    (l : ∀ {β : Type} (e : β → α) (x : ∀ z, I (e z)),
      (∀ z, v (e z) = .inl (x z)) → Num (Γ.reindex e) (fun z => ((a (e z)).number (x z)).val) →
      Word (Γ.reindex e) (fun z => w (e z)))
    (r : ∀ {β : Type} (e : β → α) (y : ∀ z, J (e z)),
      (∀ z, v (e z) = .inr (y z)) → Num (Γ.reindex e) (fun z => ((b (e z)).number (y z)).val) →
      Word (Γ.reindex e) (fun z => w (e z))) :
    Word Γ w := by
  let P := fun i => (((a i).sum (b i)).number (v i)).val < (a i).size
  have hp : Num Γ (fun i => bit (P i)) :=
    (bit_not (bit_isZero (h.size.sub hv))).congr fun _ =>
      congrArg bit (propext (by rw [Nat.sub_eq_zero_iff_le,not_le]))
  apply cases_word hp
  · let e := @Subtype.val α P
    have hx : ∀ z, ∃ x, v (e z) = .inl x := by
      intro z
      have h : (((a (e z)).sum (b (e z))).number (v (e z))).val < (a (e z)).size := z.property
      cases hh : v (e z) with
      | inl x => exact ⟨x,rfl⟩
      | inr y =>
        rw [hh,right] at h
        exact False.elim (Nat.not_lt_of_ge (Nat.le_add_right _ _) h)
    choose x he using hx
    apply l e x he
    exact (hv.reindex e).congr fun z => by rw [Function.comp_apply,he z,left]
  let e := @Subtype.val α fun i => ¬ P i
  have hy : ∀ z, ∃ y, v (e z) = .inr y := by
    intro z
    have h : ¬ (((a (e z)).sum (b (e z))).number (v (e z))).val < (a (e z)).size := z.property
    cases hh : v (e z) with
    | inl x =>
      rw [hh,left] at h
      exact False.elim (h (Fin.isLt _))
    | inr y => exact ⟨y,rfl⟩
  choose y he using hy
  apply r e y he
  exact ((hv.sub h.size).reindex e).congr fun z => by
    rw [Function.comp_apply,he z,right,Nat.add_sub_cancel_left]

end Visible
end Axes
end GI.RAM.Auxiliary.SingleExponential.Lifts
