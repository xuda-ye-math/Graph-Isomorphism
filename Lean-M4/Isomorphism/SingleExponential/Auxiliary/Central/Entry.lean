import Isomorphism.SingleExponential.Auxiliary.Central.Cube
import Mathlib.Algebra.Ring.Parity

/-!
# Entries of the signed toggle matrices

Count the occupied earlier positions and reduce modulo two. Scalar
division is implemented by inverting a one-dimensional native matrix
over the prime coordinates.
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

theorem select (P : α → Prop) [∀ i, Decidable (P i)]
    (hp : Num Γ (fun i => bit (P i))) (x y : ∀ i, (K i).F)
    (hx : Word Γ (fun i => (K i).scalar (x i)))
    (hy : Word Γ (fun i => (K i).scalar (y i))) :
    Word Γ (fun i => (K i).scalar (if P i then x i else y i)) := by
  apply (Word.iteEq hp (Num.const _ 1) hx hy).congr
  intro i
  by_cases e : P i <;> simp [e]

theorem parity {n : ℕ} (F : Type) [Field F] (x : Clifford.Bits (Fin n)) (j : Fin n) :
    Clifford.weight F j x =
      if (∑ k, bit (k < j ∧ x k = true)) % 2 = 0 then 1 else -1 := by
  simp only [← Nat.even_iff,← neg_one_pow_eq_ite,← Finset.prod_pow_eq_pow_sum,
    Clifford.weight,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro k _
  by_cases hk : k < j <;> cases x k <;> simp [Clifford.sign,hk,bit]

include h

theorem reciprocal (x : ∀ i, (K i).F) (he : ∀ i, x i ≠ 0)
    (hx : Word Γ (fun i => (K i).scalar (x i))) :
    Word Γ (fun i => (K i).scalar (x i)⁻¹) := by
  have a : Axes.Visible Γ K (fun _ => Axes.unit) := ⟨h,Num.const _ 1⟩
  let c := fun i => Units.mk0 (x i) (he i)
  let M := fun i => Matrix.GeneralLinearGroup.scalar Unit (c i)
  have hv := a.inv M (a.scalar c hx)
  apply (a.read _ hv (fun _ => ()) (fun _ => ()) (Num.const _ 0) (Num.const _ 0)).congr
  intro i
  simp only [M,← map_inv,Matrix.GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,
    Matrix.diagonal_apply_eq,Units.val_inv_eq_inv_val,Units.val_mk0,c]

theorem half (ht : ∀ i, (2 : (K i).F) ≠ 0) :
    Word Γ (fun i => (K i).scalar (2 : (K i).F)⁻¹) := by
  apply reciprocal h _ ht
  apply (sub_row h.prime h.one (neg_row h.prime h.one)).congr
  intro i
  rw [sub_neg_eq_add,one_add_one_eq_two]

variable (hn : Num Γ n) (x y : ∀ i, Clifford.Bits (Fin (n i)))
    (hx : SubsetBits Γ x) (hy : SubsetBits Γ y)
    (j : ∀ i, Fin (n i)) (hj : Num Γ (fun i => (j i).val))

include hn hx hj

theorem weight : Word Γ (fun i => (K i).scalar (Clifford.weight (K i).F (j i) (x i))) := by
  let e := fun i (k : Fin (n i)) => bit (k < j i ∧ x i k = true)
  have lt : Num (Γ.bindFin n) (fun z => bit (z.2 < j z.1)) := by
    apply (bit_not (bit_isZero ((hj.liftFin n).sub (Num.finIndex Γ n)))).congr
    intro z
    rw [Nat.sub_eq_zero_iff_le,not_le]
    rfl
  have count := Num.sumFin hn (f := e) (bit_and lt hx)
  have test := bit_isZero (Coeff.residue count (Num.const _ 2))
  apply (select _ test (fun _ => 1) (fun _ => -1) h.one (neg_row h.prime h.one)).congr
  exact fun i => congrArg (K i).scalar (parity _ (x i) (j i)).symm

include hy

theorem toggle : Word Γ (fun i => (K i).scalar (Clifford.e (K i).F (j i) (x i) (y i))) :=
  select _ ((hx.toggle j hj).same hy hn) _ (fun _ => 0) (weight h hn x hx j hj) h.zero

theorem difference (k : ∀ i, Fin (n i)) (hk : Num Γ (fun i => (k i).val)) :
    Word Γ (fun i => (K i).scalar (Clifford.diff (K i).F (j i) (k i) (x i) (y i))) :=
  sub_row h.prime (toggle h hn x y hx hy j hj) (toggle h hn x y hx hy k hk)

theorem cubic (a b : ∀ i, Fin (n i))
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val))
    (ht : ∀ i, (2 : (K i).F) ≠ 0) :
    Word Γ (fun i => (K i).scalar (Clifford.z (K i).F (a i) (b i) (j i) (x i) (y i))) := by
  have part (k : ∀ i, Fin (n i)) (hk : Num Γ (fun i => (k i).val)) :=
    h.mul _ _ (weight h hn x hx k hk)
      (difference h hn _ y (hx.toggle k hk) hy b hb j hj)
  apply (h.mul _ _ (half h ht) (sub_row h.prime (part a ha) (part b hb))).congr
  intro i
  simp only [Ground.scalar,Clifford.z,Matrix.smul_apply,smul_eq_mul,Clifford.diff,
    sub_mul,Matrix.sub_apply,Clifford.row]

end Entry

end GI.RAM.Auxiliary.SingleExponential.Lifts
